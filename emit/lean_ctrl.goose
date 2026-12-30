// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Lean 4 expression emitter with implicit widening casts, debug-mode checks,
// and monadic statement hoisting for short-circuit / conditional abort safety.

import std;
import model.db;
import config.loader;
import sema.aborts;
import .lean_fmt;

struct EmitCtx {
    tmp_counter:      i32  = 0,
    ret_is_void:      bool = false,
    ret_count:        i32  = 0,
    mut_ref_count:    i32  = 0,
    mr_buf:           u8[>..]&,
    mr_offs:          i32[>..]&,
    mr_lens:          i32[>..]&,
    in_abort_fn:      bool = false,
    in_io_fn:         bool = false,
    defer_nodes:      i32[>..]&,
    defer_marks:      i32[>..]&,
    loop_defer_marks: i32[>..]&,
    in_defer:         bool      = false,
    buf_overflow:     bool      = false,
    has_err:          bool      = false,
    err_msg:          u8[..128] = [],
    fn_node:          i32       = -1,
    // The variables the function writes (collect_written_names): a `let`
    // or parameter among them is bound `let mut`.
    written: u8[..64][>..]&,
    // The enclosing `for &x` loops that write their element back: what each
    // iterates, its loop depth (loop_defer_marks.len), and two strings each
    // in wb_buf, the index and the binder.
    wb_nodes: i32[>..]&,
    wb_loops: i32[>..]&,
    wb_buf:   u8[>..]&,
    wb_offs:  i32[>..]&,
    wb_lens:  i32[>..]&,
}

fn ec_set_err(ec: EmitCtx&, msg: const u8[:]) {
    if !ec.has_err {
        ec.has_err = true;
        copy_bounded_str(ec.err_msg, msg);
    }
}

fn push_str_list(buf: u8[>..]&, offs: i32[>..]&, lens: i32[>..]&, s: const u8[:]) {
    offs.push(buf.len as i32);
    lens.push(s.len as i32);
    buf.append(s);
}

fn get_str_list(buf: const u8[:], offs: const i32[:], lens: const i32[:], idx: i64) -> const u8[:] {
    guard idx >= 0 && idx < offs.len && idx < lens.len else { return ""; }
    let off = offs[idx] as i64;
    let ln = lens[idx] as i64;
    guard off >= 0 && ln >= 0 && add_i64(off, ln) <= buf.len else { return ""; }
    return buf[off..add_i64(off, ln)];
}

fn ec_push_mr(ec: EmitCtx&, name: const u8[:]) {
    push_str_list(ec.mr_buf, ec.mr_offs, ec.mr_lens, name);
}

fn ec_mr_count(ec: const EmitCtx&) -> i64 {
    return ec.mr_offs.len;
}

fn ec_mr_at(ec: const EmitCtx&, idx: i64) -> const u8[:] {
    return get_str_list(ec.mr_buf[..], ec.mr_offs[..], ec.mr_lens[..], idx);
}

fn fresh_tmp(ec: EmitCtx&, buf: u8[>..]&) {
    buf.clear();
    buf.append("_h");
    format_int(buf, ec.tmp_counter);
    ec.tmp_counter = inc_i32(ec.tmp_counter);
}

fn is_abort_callee_node(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    let idx = find_plan_by_node(db, st, node_id);
    guard idx >= 0 && idx < st.plans.len else { return false; }
    return st.plans[idx].may_abort;
}

fn call_has_mut_ref(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    guard k == AstKind.CallExpr || k == AstKind.UfcsCallExpr else { return false; }
    let idx = find_plan_by_node(db, st, node_id);
    return idx >= 0 && idx < st.plans.len && st.plans[idx].mut_ref_count > 0;
}

recursive fn subtree_has_mut_ref(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if call_has_mut_ref(db, st, node_id) { return true; }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_has_mut_ref(db, st, child) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

fn is_pat_wildcard(pat_raw: const u8[:]) -> bool {
    return trim_ascii_ws(pat_raw) == "_";
}

fn is_pat_node_wild(db: const CompilerDb&, arm_id: i32) -> bool {
    guard arm_id >= 0 && arm_id < db.nodes.len else { return false; }
    if db.nodes[arm_id].extra_count > 0 {
        let p = db.nodes[arm_id].extra_start;
        if p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.PatWild {
            return true;
        }
    }
    return is_pat_wildcard(text_of(db, db.nodes[arm_id].span));
}

fn is_relational_op(op: u8) -> bool {
    return op == TOK_LT || op == TOK_LE || op == TOK_GT || op == TOK_GE;
}

fn write_one_pat_bound(
    db:       const CompilerDb&,
    st:       const AnalysisState&,
    file_id:  i32,
    raw:      const u8[:],
    is_neg:   bool,
    out:      u8[>..]&,
    scrut_ty: TyKind = TyKind.Unknown,
) {
    let p = trim_ascii_ws(raw);
    guard p.len > 0 else { out.append("0"); return; }
    if is_neg { out.append("(-"); }
    if p[0] == '\'' {
        format_int(out, decode_char_literal(p));
    } else if (p[0] >= '0' && p[0] <= '9') || p[0] == '-' {
        write_lean_int_lit(out, p);
    } else {
        write_pat_const_name(db, st, file_id, p, out, scrut_ty);
    }
    if is_neg { out.append(")"); }
}

fn fn_has_emitted_ns_collision(db: const CompilerDb&, st: const AnalysisState&, fn_sym: i32) -> bool {
    return sym_has_emitted_ns_collision(db, st, fn_sym);
}

// Whether declaration `other` has `sym`'s name in another namespace.
fn names_clash(db: const CompilerDb&, other: i32, sym: i32) -> bool {
    guard other >= 0 && other < db.symbols.len && other != sym && sym_kind_group(db.symbols[other].kind) != 0 else { return false; }
    guard strip_ns_prefix(text_of(db, db.symbols[other].name_span)) == strip_ns_prefix(text_of(db, db.symbols[sym].name_span)) else { return false; }
    return ns_of_qual(text_of(db, db.symbols[other].qual_span)) != ns_of_qual(text_of(db, db.symbols[sym].qual_span));
}

// Whether another declaration of the module, the functions written and
// the types and constants declared (used_types, used_consts), has
// `sym_id`'s name in another namespace (goose_spec.md §11.1): a function, a
// type or a constant alike, as the module's one Lean namespace holds them
// all (`struct root` beside `fn names::root`). Each is then written with
// its namespace (write_lean_sym_ident), in its declaration and its uses.
fn sym_has_emitted_ns_collision(db: const CompilerDb&, st: const AnalysisState&, sym_id: i32) -> bool {
    guard sym_id >= 0 && sym_id < db.symbols.len && sym_kind_group(db.symbols[sym_id].kind) != 0 else { return false; }
    for t in st.used_types {
        if names_clash(db, t, sym_id) { return true; }
    }
    for c in st.used_consts {
        if names_clash(db, c, sym_id) { return true; }
    }
    for ti in st.topo.len {
        if names_clash(db, st.plans[st.topo[ti]].fn_sym, sym_id) { return true; }
    }
    return false;
}

// The type a named constant is declared at: a global without a written
// type whose initializer is an integer constant expression (goose_spec.md
// §3.1), an Int64, or a UInt64 where a literal above i64.max decides it, as
// write_const_decl declares it; Unknown for any other symbol, a global
// whose initializer commits it to a type (`3 as u8`) too.
fn named_const_decl_ty(db: const CompilerDb&, sym: i32) -> TyKind {
    guard sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym else { return TyKind.Unknown; }
    guard trim_ascii_ws(text_of(db, db.symbols[sym].type_span)).len == 0 else { return TyKind.Unknown; }
    let decl = db.symbols[sym].decl_node;
    let rhs = if decl >= 0 && decl < db.nodes.len { db.nodes[decl].first } else { -1 };
    guard rhs >= 0 && rhs < db.nodes.len && db.nodes[rhs].ty_kind == TyKind.IntLit else { return TyKind.Unknown; }
    return if int_const_is_u64(db, rhs) { TyKind.U64 } else { TyKind.I64 };
}

// A constant used at type `use_ty`. A named constant adapts to it as its
// value would if written there (goose_spec.md §3.1): `b + SZ` with `b: u8`
// is an 8-bit add. Goose takes such a use only where the value fits, so
// the wrapping cast is exact, and it gives `~c` the value `~c` has at that
// width; at a float the value converts as an integer constant does.
fn write_const_at(db: const CompilerDb&, st: const AnalysisState&, sym: i32, use_ty: TyKind, out: u8[>..]&) {
    let decl_ty = named_const_decl_ty(db, sym);
    let adapt = decl_ty != TyKind.Unknown && use_ty != decl_ty && (is_int_ty(use_ty) || is_float_ty(use_ty));
    if adapt { out.append(if is_float_ty(use_ty) { "(Hiss.intToFloat " } else { "(Hiss.cast " }); }
    write_lean_sym_ident(db, sym, sym_has_emitted_ns_collision(db, st, sym), out);
    if adapt {
        out.append(" : ");
        out.append(lean_ty_kind_name(use_ty));
        out.append(")");
    }
}

// A constant a pattern names (goose_spec.md §8.1: `GROUND`, `world::GATE`,
// `::GATE`), under the name its declaration has, as an expression writes it,
// at the scrutinee's type.
fn write_pat_const_name(
    db:       const CompilerDb&,
    st:       const AnalysisState&,
    file_id:  i32,
    name:     const u8[:],
    out:      u8[>..]&,
    scrut_ty: TyKind = TyKind.Unknown,
) {
    let sid = find_symbol_in_file(db, file_id, name);
    if sid >= 0 && sid < db.symbols.len && db.symbols[sid].kind == SymKind.ConstSym {
        write_const_at(db, st, sid, scrut_ty, out);
        return;
    }
    write_lean_ident(out, name);
}

fn write_one_match_pat(
    db:        const CompilerDb&,
    st:        const AnalysisState&,
    scrut_sym: i32,
    file_id:   i32,
    pat:       const u8[:],
    out:       u8[>..]&,
    scrut_ty:  TyKind = TyKind.Unknown,
) {
    let p = trim_ascii_ws(pat);
    guard p.len > 0 else { out.append("0"); return; }
    if p[0] == '\'' {
        format_int(out, decode_char_literal(p));
        return;
    }
    let neg_name = if p[0] == '-' { trim_ascii_ws(p[1..]) } else { "" };
    if neg_name.len > 0 && (neg_name[0] < '0' || neg_name[0] > '9') {
        out.append("(-");
        write_pat_const_name(db, st, file_id, neg_name, out, scrut_ty);
        out.append(")");
        return;
    }
    if (p[0] >= '0' && p[0] <= '9') || p[0] == '-' {
        write_lean_int_lit(out, p);
        return;
    }
    if scrut_sym >= 0 && scrut_sym < db.symbols.len && db.symbols[scrut_sym].kind == SymKind.EnumSym {
        if slice_find(p, ".") < 0 && slice_find(p, "::") < 0 && enum_has_variant(db, scrut_sym, p) {
            write_lean_sym_ident(db, scrut_sym, sym_has_emitted_ns_collision(db, st, scrut_sym), out);
            out.append(".");
            write_lean_member_ident(out, p);
            return;
        }
    }
    write_pat_const_name(db, st, file_id, p, out, scrut_ty);
}

fn write_one_pat_cond_str(
    db:         const CompilerDb&,
    st:         const AnalysisState&,
    scrut_sym:  i32,
    scrut_expr: const u8[:],
    file_id:    i32,
    p:          const u8[:],
    out:        u8[>..]&,
    scrut_ty:   TyKind = TyKind.Unknown,
) {
    let lo_s, hi_s, has_dots = split_at_str(p, "..");
    if has_dots && trim_ascii_ws(lo_s).len > 0 && trim_ascii_ws(hi_s).len > 0 {
        out.append("((");
        out.append(scrut_expr);
        out.append(" >= ");
        write_one_match_pat(db, st, scrut_sym, file_id, lo_s, out, scrut_ty);
        out.append(") && (");
        out.append(scrut_expr);
        out.append(" < ");
        write_one_match_pat(db, st, scrut_sym, file_id, hi_s, out, scrut_ty);
        out.append("))");
        return;
    }
    out.append("(");
    out.append(scrut_expr);
    out.append(" == ");
    write_one_match_pat(db, st, scrut_sym, file_id, p, out, scrut_ty);
    out.append(")");
}

recursive fn write_pat_node_cond(
    db:         const CompilerDb&,
    st:         const AnalysisState&,
    scrut_sym:  i32,
    scrut_expr: const u8[:],
    pat_id:     i32,
    out:        u8[>..]&,
    scrut_ty:   TyKind = TyKind.Unknown,
) {
    guard pat_id >= 0 && pat_id < db.nodes.len else { out.append("true"); return; }
    let pn = db.nodes[pat_id];
    if pn.kind == AstKind.PatWild { out.append("true"); return; }
    if pn.kind == AstKind.PatOr {
        var child = pn.first;
        var first = true;
        for step in db.nodes.len {
            guard child >= 0 && child < db.nodes.len else { break; }
            if !first { out.append(" || "); }
            write_pat_node_cond(db, st, scrut_sym, scrut_expr, child, out, scrut_ty);
            first = false;
            child = db.nodes[child].next;
        }
        if first { out.append("true"); }
        return;
    }
    if pn.kind == AstKind.PatRange {
        let lo_n = pn.first;
        let hi_n = if lo_n >= 0 { db.nodes[lo_n].next } else { -1 };
        let neg_lo = (pn.extra_flags & PAT_FLAG_NEG_LO) != 0;
        let neg_hi = (pn.extra_flags & PAT_FLAG_NEG_HI) != 0;
        out.append("((");
        out.append(scrut_expr);
        out.append(" >= ");
        write_one_pat_bound(db, st, pn.span.file_id, if lo_n >= 0 { text_of(db, db.nodes[lo_n].span) } else { "0" }, neg_lo, out, scrut_ty);
        out.append(") && (");
        out.append(scrut_expr);
        out.append(" < ");
        write_one_pat_bound(db, st, pn.span.file_id, if hi_n >= 0 { text_of(db, db.nodes[hi_n].span) } else { "0" }, neg_hi, out, scrut_ty);
        out.append("))");
        return;
    }
    write_one_pat_cond_str(db, st, scrut_sym, scrut_expr, pn.span.file_id, text_of(db, pn.span), out, scrut_ty);
}

fn write_match_pat_cond(
    db:         const CompilerDb&,
    st:         const AnalysisState&,
    scrut_sym:  i32,
    scrut_expr: const u8[:],
    file_id:    i32,
    pat_raw:    const u8[:],
    out:        u8[>..]&,
    scrut_ty:   TyKind = TyKind.Unknown,
) {
    var rest = trim_ascii_ws(pat_raw);
    var first = true;
    for step in inc_i64(rest.len) {
        let part, tail, has_comma = split_match_pat(rest);
        let p = trim_ascii_ws(part);
        if p.len > 0 {
            if !first { out.append(" || "); }
            write_one_pat_cond_str(db, st, scrut_sym, scrut_expr, file_id, p, out, scrut_ty);
            first = false;
        }
        if !has_comma { break; }
        rest = tail;
    }
    if first { out.append("true"); }
}

// An arm's pattern as a condition on the scrutinee `scrut_expr`, whose type
// `scrut_ty` a named constant in it adapts to.
fn write_arm_pat_cond(
    db:         const CompilerDb&,
    st:         const AnalysisState&,
    scrut_sym:  i32,
    scrut_expr: const u8[:],
    arm_id:     i32,
    out:        u8[>..]&,
    scrut_ty:   TyKind = TyKind.Unknown,
) {
    if arm_id >= 0 && arm_id < db.nodes.len && db.nodes[arm_id].extra_count > 0 {
        let pat_id = db.nodes[arm_id].extra_start;
        if pat_id >= 0 && pat_id < db.nodes.len {
            let pk = db.nodes[pat_id].kind;
            if pk == AstKind.PatOr || pk == AstKind.PatRange || pk == AstKind.PatWild {
                write_pat_node_cond(db, st, scrut_sym, scrut_expr, pat_id, out, scrut_ty);
                return;
            }
        }
    }
    let arm_sp = db.nodes[arm_id].span;
    write_match_pat_cond(db, st, scrut_sym, scrut_expr, arm_sp.file_id, text_of(db, arm_sp), out, scrut_ty);
}

fn arm_has_variant_binder(db: const CompilerDb&, arm_id: i32) -> bool {
    guard arm_id >= 0 && arm_id < db.nodes.len && db.nodes[arm_id].extra_count > 0 else {
        return false;
    }
    let pat_id = db.nodes[arm_id].extra_start;
    guard pat_id >= 0 && pat_id < db.nodes.len else { return false; }
    return db.nodes[pat_id].kind == AstKind.PatVariant
        && trim_ascii_ws(text_of(db, db.nodes[pat_id].aux_span)).len > 0;
}

fn write_empty_array_atom(db: const CompilerDb&, node_id: i32, out: u8[>..]&) {
    let tk = db.nodes[node_id].ty_kind;
    if tk == TyKind.ByteBuf || tk == TyKind.ByteSlice {
        out.append("(#[] : Array UInt8)");
    } else {
        out.append("#[]");
    }
}

// str or exit (hiss lean --io) where an argument needs lowering.
recursive fn lower_io_builtin_call(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..4096]&,
) {
    let is_exit = strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[node_id].span))) == "exit";
    var parts: u8[..4096] = [];
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        var av: u8[..4096] = [];
        lower_expr_buf(db, st, ec, child, depth, out, av);
        if is_exit {
            bapp(ec, parts, exit_call_prefix());
            bapp(ec, parts, av[..]);
            bapp(ec, parts, exit_call_suffix(db, node_id));
        } else {
            if parts.len > 0 { bapp(ec, parts, " ++ "); }
            bapp(ec, parts, rendered_prefix(db, child));
            bapp(ec, parts, av[..]);
            bapp(ec, parts, rendered_suffix(db, child));
        }
        child = db.nodes[child].next;
    }
    if is_exit {
        finish_lowered(out, ec, depth, parts[..], val);
        return;
    }
    val.clear();
    if parts.len == 0 {
        bapp(ec, val, "(#[] : Array UInt8)");
        return;
    }
    bapp(ec, val, "(");
    bapp(ec, val, parts[..]);
    bapp(ec, val, ")");
}

// `abort(msg)` or `panic(msg)`, the builtins: Hiss.abort takes no message,
// so the call is written without its argument.
fn is_abort_builtin_call(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, pidx: i32) -> bool {
    guard db.nodes[node_id].kind == AstKind.CallExpr else { return false; }
    let is_ext = pidx >= 0 && pidx < st.plans.len
        && (db.nodes[st.plans[pidx].fn_node].flags & FN_FLAG_EXTERN) != 0;
    guard pidx < 0 || is_ext else { return false; }
    return lean_scalar_builtin_name(trim_ascii_ws(text_of(db, db.nodes[node_id].span))) == "Hiss.abort";
}

// A call of the I/O builtin `base` (hiss lean --io): not a function of the
// program of that name.
fn is_io_builtin_call(db: const CompilerDb&, node_id: i32, pidx: i32, base: const u8[:]) -> bool {
    guard pidx < 0 && db.nodes[node_id].kind == AstKind.CallExpr else { return false; }
    return strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[node_id].span))) == base;
}

fn renders_as_bytes(db: const CompilerDb&, node_id: i32) -> bool {
    let tk = db.nodes[node_id].ty_kind;
    return tk == TyKind.ByteSlice || tk == TyKind.ByteBuf || db.nodes[node_id].kind == AstKind.StringLit;
}

// One argument of print, format or str as the bytes Goose writes for it
// (the sema allows integers, bools and byte strings), around the argument:
// a byte string as it is, another value through Lean's toString, which
// writes integers and bools as Goose does.
// A comparison is a Prop in Lean, which toString does not take: a bool is
// ascribed `Bool` first.
fn rendered_prefix(db: const CompilerDb&, node_id: i32) -> const u8[:] {
    if renders_as_bytes(db, node_id) { return "("; }
    return if db.nodes[node_id].ty_kind == TyKind.Bool { "(toString ((" } else { "(toString (" };
}

fn rendered_suffix(db: const CompilerDb&, node_id: i32) -> const u8[:] {
    if renders_as_bytes(db, node_id) { return ")"; }
    return if db.nodes[node_id].ty_kind == TyKind.Bool { " : Bool))).toUTF8.data" } else { ")).toUTF8.data" };
}

// The same for print, as a String.
fn printed_prefix(db: const CompilerDb&, node_id: i32) -> const u8[:] {
    if renders_as_bytes(db, node_id) { return "(_ioFmtBytes ("; }
    return if db.nodes[node_id].ty_kind == TyKind.Bool { "(toString ((" } else { "(toString (" };
}

fn printed_suffix(db: const CompilerDb&, node_id: i32) -> const u8[:] {
    return if !renders_as_bytes(db, node_id) && db.nodes[node_id].ty_kind == TyKind.Bool { " : Bool)))" } else { "))" };
}

// `exit(code)` (hiss lean --io): IO.Process.exit with the code's low byte,
// the status a process gets; around the code.
fn exit_call_prefix() -> const u8[:] {
    return "IO.Process.exit (Hiss.cast (";
}

fn exit_call_suffix(db: const CompilerDb&, node_id: i32) -> const u8[:] {
    let a = db.nodes[node_id].first;
    return if a >= 0 && is_int_ty(db.nodes[a].ty_kind) { ") : UInt8)" } else { " : Int64) : UInt8)" };
}

// `str(a, b, ...)`: the bytes of each argument, rendered, in order.
recursive fn write_str_inline(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, out: u8[>..]&) {
    var child = db.nodes[node_id].first;
    if child < 0 {
        out.append("(#[] : Array UInt8)");
        return;
    }
    out.append("(");
    var first = true;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if !first { out.append(" ++ "); }
        out.append(rendered_prefix(db, child));
        write_inline_expr(db, st, child, out, false);
        out.append(rendered_suffix(db, child));
        first = false;
        child = db.nodes[child].next;
    }
    out.append(")");
}

fn write_expr_atom(db: const CompilerDb&, node_id: i32, out: u8[>..]&) {
    let k = db.nodes[node_id].kind;
    let sp = db.nodes[node_id].span;
    if k == AstKind.IntLit { write_lean_int_lit(out, text_of(db, sp)); return; }
    if k == AstKind.FloatLit { write_lean_float_lit(out, text_of(db, sp)); return; }
    if k == AstKind.CharLit { format_int(out, decode_char_literal(text_of(db, sp))); return; }
    if k == AstKind.BoolLit {
        out.append(if db.nodes[node_id].const_val != 0 { "true" } else { "false" });
        return;
    }
    if k == AstKind.NullLit { out.append("none"); return; }
    if k == AstKind.SelfExpr { out.append("self"); return; }
    if k == AstKind.StringLit { write_lean_byte_array_lit(out, text_of(db, sp)); return; }
    let raw = trim_ascii_ws(text_of(db, sp));
    if k == AstKind.ArrayLit {
        if raw.len == 0 { write_empty_array_atom(db, node_id, out); return; }
        write_lean_array_lit(raw, out);
        return;
    }
    if raw.len >= 2 && raw[0] == '"' { write_lean_byte_array_lit(out, raw); return; }
    if slice_starts_with(raw, "default<") && slice_ends_with(raw, ">()") {
        let aux_ty = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
        if aux_ty.len > 0 {
            write_lean_default_ty(aux_ty, out);
            return;
        }
        write_lean_default_expr(raw, out);
        return;
    }
    if raw == "[]" { write_empty_array_atom(db, node_id, out); return; }
    write_lean_ident(out, text_of(db, sp));
}

recursive fn write_lean_type_sym(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    file_id: i32,
    raw:     const u8[:],
    out:     u8[>..]&,
) {
    let t, is_opt = strip_ty_quals(raw);
    if is_opt {
        out.append("Option ");
        if lean_type_needs_parens(t) {
            out.append("(");
            write_lean_type_sym(db, st, file_id, t, out);
            out.append(")");
        } else {
            write_lean_type_sym(db, st, file_id, t, out);
        }
        return;
    }
    if t == "u8[:]" || t == "u8[>..]" || t == "u8[>..<]" || is_bounded_byte_vec_ty(t) {
        out.append("Array UInt8");
        return;
    }
    if slice_ends_with(t, "]") {
        let lb = find_outer_bracket(t);
        if lb > 0 && inc_i64(lb) < t.len {
            let elem = trim_ascii_ws(t[..lb]);
            let dim = trim_ascii_ws(t[inc_i64(lb)..dec_i64(t.len)]);
            if classify_array_suffix(dim) != ArrayKind.None {
                out.append("Array ");
                if lean_type_needs_parens(elem) {
                    out.append("(");
                    write_lean_type_sym(db, st, file_id, elem, out);
                    out.append(")");
                } else {
                    write_lean_type_sym(db, st, file_id, elem, out);
                }
                return;
            }
        }
    }
    let pk = ty_kind_from_prim_name_v2(t);
    if pk != TyKind.Unknown {
        out.append(lean_ty_kind_name(pk));
        return;
    }
    // A type alias is written as the type it names (alias_target_desc).
    let td = parse_type_desc(db, t, file_id);
    if (td.kind == TyKind.Struct || td.kind == TyKind.Enum) && td.sym_id >= 0 && td.sym_id < db.symbols.len {
        write_lean_sym_ident(db, td.sym_id, sym_has_emitted_ns_collision(db, st, td.sym_id), out);
        return;
    }
    if is_scalar_ty_kind(td.kind) {
        out.append(lean_ty_kind_name(td.kind));
        return;
    }
    write_lean_raw_ident(out, strip_ns_prefix(t));
}

fn write_struct_lit_type(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, out: u8[>..]&) {
    let sp = db.nodes[node_id].span;
    let sname = trim_ascii_ws(text_of(db, sp));
    let tsym = db.nodes[node_id].ty_sym;
    if tsym >= 0 && tsym < db.symbols.len && db.symbols[tsym].kind == SymKind.StructSym {
        write_lean_sym_ident(db, tsym, sym_has_emitted_ns_collision(db, st, tsym), out);
        return;
    }
    let sid = find_symbol_in_file(db, sp.file_id, sname);
    if sid >= 0 && sid < db.symbols.len && db.symbols[sid].kind == SymKind.StructSym {
        write_lean_sym_ident(db, sid, sym_has_emitted_ns_collision(db, st, sid), out);
        return;
    }
    write_lean_ident(out, sname);
}

// `default<T>()` (goose_spec.md §4.2) as write_lean_default_ty writes it,
// with the type's names resolved where it is written, as uses of a type
// renamed for a namespace collision need.
recursive fn write_lean_default_ty_sym(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    file_id: i32,
    raw_ty:  const u8[:],
    out:     u8[>..]&,
) {
    let ty_s, is_opt = strip_ty_quals(raw_ty);
    if is_opt {
        out.append("(none : ");
        write_lean_type_sym(db, st, file_id, raw_ty, out);
        out.append(")");
        return;
    }
    let elem_s, dim, is_farr = split_fixed_array_ty_v2(ty_s);
    if is_farr {
        out.append("(Array.replicate ");
        if is_all_ascii_digits(dim) {
            out.append(dim);
        } else {
            out.append("(");
            write_lean_ident(out, dim);
            out.append(").toNatClampNeg");
        }
        out.append(" ");
        write_lean_default_ty_sym(db, st, file_id, elem_s, out);
        out.append(")");
        return;
    }
    if ty_s == "u8[:]" || ty_s == "u8[>..]" || ty_s == "u8[>..<]" || is_bounded_byte_vec_ty(ty_s) {
        out.append("(#[] : Array UInt8)");
        return;
    }
    out.append("(default : ");
    write_lean_type_sym(db, st, file_id, ty_s, out);
    out.append(")");
}

// `default<T>()` with the type the parser recorded for it, or false.
fn write_default_call_sym(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, out: u8[>..]&) -> bool {
    let asp = db.nodes[node_id].aux_span;
    let ty = trim_ascii_ws(text_of(db, asp));
    guard ty.len > 0 && slice_starts_with(trim_ascii_ws(text_of(db, db.nodes[node_id].span)), "default<") else { return false; }
    write_lean_default_ty_sym(db, st, asp.file_id, ty, out);
    return true;
}

// The default value of a type (goose_spec.md §4.2): 0, false, an empty
// array, a fixed array of default values, none, and for a struct or an enum
// Lean's `default`, which the derived Inhabited builds from the declared
// field defaults and the fields' own defaults (a struct), or as the first
// variant (an enum), as Goose does.
recursive fn write_lean_zero_value(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    file_id: i32,
    raw_ty:  const u8[:],
    out:     u8[>..]&,
) {
    let t, is_opt = strip_ty_quals(raw_ty);
    if is_opt { out.append("none"); return; }
    if t == "u8[:]" || t == "u8[>..]" || t == "u8[>..<]" || is_bounded_byte_vec_ty(t) {
        out.append("(#[] : Array UInt8)");
        return;
    }
    let elem, dim, is_farr = split_fixed_array_ty_v2(t);
    if is_farr {
        out.append("(Array.replicate ");
        if is_all_ascii_digits(dim) { out.append(dim); }
        else {
            out.append("(");
            write_lean_ident(out, dim);
            out.append(").toNatClampNeg");
        }
        out.append(" ");
        write_lean_zero_value(db, st, file_id, elem, out);
        out.append(")");
        return;
    }
    if slice_ends_with(t, "]") { out.append("#[]"); return; }
    let pk = ty_kind_from_prim_name_v2(t);
    if is_int_ty(pk) || is_float_ty(pk) { out.append("0"); return; }
    if pk == TyKind.Bool { out.append("false"); return; }
    out.append("(default : ");
    write_lean_type_sym(db, st, file_id, t, out);
    out.append(")");
}

// The fields a literal ending in `..` leaves out that declare no default
// (rest_field_is_filled): each takes its type's default value
// (goose_spec.md §4.2); the structure supplies the declared defaults
// itself. Returns how many there are, and writes them unless `dry`.
fn write_rest_fields(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    first:   bool,
    dry:     bool,
    out:     u8[>..]&,
) -> i32 {
    let decl = struct_lit_decl(db, node_id);
    guard decl >= 0 else { return 0; }
    var count: i32 = 0;
    var f = db.nodes[decl].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if rest_field_is_filled(db, node_id, f) {
            if !dry {
                if !first || count > 0 { out.append(", "); }
                write_lean_member_ident(out, text_of(db, db.nodes[f].span));
                out.append(" := ");
                let fsp = db.nodes[f].aux_span;
                write_lean_zero_value(db, st, fsp.file_id, text_of(db, fsp), out);
            }
            count = inc_i32(count);
        }
        f = db.nodes[f].next;
    }
    return count;
}

// The value of the `k`-th field a struct or variant literal `lit` writes,
// its field `f`: the `k`-th of `vals` where the caller lowered the values
// first (lower_struct_lit), else the value written inline.
fn write_lit_field_value(
    db:    const CompilerDb&,
    st:    const AnalysisState&,
    lit:   i32,
    f:     i32,
    k:     i32,
    vbuf:  const u8[:],
    voffs: const i32[:],
    vlens: const i32[:],
    out:   u8[>..]&,
) {
    if k < voffs.len {
        out.append(get_str_list(vbuf, voffs, vlens, k));
        return;
    }
    // A limited array field checks the value against its capacity.
    let cap = lit_field_fit_cap(db, lit, f);
    if cap >= 0 { write_fit_open(out); }
    write_inline_expr(db, st, db.nodes[f].first, out, false);
    if cap >= 0 { write_fit_close(out, cap); }
}

// A variant literal (`Shape.Circle { r: 1 }`, goose_spec.md §4.2) is its
// constructor applied to the fields by name, `(Shape.Circle (r := 1))`;
// the fields `..` leaves out take their types' default values. Values as
// write_lit_field_value gives them.
fn write_variant_lit_vals(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    vsym:    i32,
    vbuf:    const u8[:],
    voffs:   const i32[:],
    vlens:   const i32[:],
    out:     u8[>..]&,
) {
    let esym = db.symbols[vsym].ty_sym;
    out.append("(");
    write_lean_sym_ident(db, esym, sym_has_emitted_ns_collision(db, st, esym), out);
    out.append(".");
    write_lean_member_ident(out, text_of(db, db.symbols[vsym].name_span));
    var cur = db.nodes[node_id].first;
    var k: i32 = 0;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.FieldDecl {
            out.append(" (");
            write_lean_ident(out, text_of(db, db.nodes[cur].span));
            out.append(" := ");
            write_lit_field_value(db, st, node_id, cur, k, vbuf, voffs, vlens, out);
            out.append(")");
            k = inc_i32(k);
        }
        cur = db.nodes[cur].next;
    }
    var f = db.nodes[db.symbols[vsym].decl_node].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if rest_field_is_filled(db, node_id, f) {
            out.append(" (");
            write_lean_ident(out, text_of(db, db.nodes[f].span));
            out.append(" := ");
            let fsp = db.nodes[f].aux_span;
            write_lean_zero_value(db, st, fsp.file_id, text_of(db, fsp), out);
            out.append(")");
        }
        f = db.nodes[f].next;
    }
    out.append(")");
}

fn write_struct_lit_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
) {
    write_struct_lit_vals(db, st, node_id, "", [], [], out);
}

// A struct or variant literal (goose_spec.md §4.2): the fields it writes,
// by name (a positional literal's named after their fields by the HIR),
// then the fields `..` leaves out at their types' default values. Values
// as write_lit_field_value gives them, so the inline and the lowered
// literal (lower_struct_lit) are one.
fn write_struct_lit_vals(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    vbuf:    const u8[:],
    voffs:   const i32[:],
    vlens:   const i32[:],
    out:     u8[>..]&,
) {
    let vsym = variant_lit_sym(db, node_id);
    if vsym >= 0 && db.symbols[vsym].decl_node >= 0 {
        write_variant_lit_vals(db, st, node_id, vsym, vbuf, voffs, vlens, out);
        return;
    }
    let first_f = db.nodes[node_id].first;
    if first_f < 0 && write_rest_fields(db, st, node_id, true, true, out) == 0 {
        out.append("({ } : ");
        write_struct_lit_type(db, st, node_id, out);
        out.append(")");
        return;
    }
    out.append("({ ");
    var cur = first_f;
    var first = true;
    var k: i32 = 0;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.FieldDecl {
            if !first { out.append(", "); }
            write_lean_member_ident(out, text_of(db, db.nodes[cur].span));
            out.append(" := ");
            write_lit_field_value(db, st, node_id, cur, k, vbuf, voffs, vlens, out);
            first = false;
            k = inc_i32(k);
        }
        cur = db.nodes[cur].next;
    }
    let _ = write_rest_fields(db, st, node_id, first, false, out);
    out.append(" } : ");
    write_struct_lit_type(db, st, node_id, out);
    out.append(")");
}

fn write_field_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
    paren:   bool,
) {
    let base = db.nodes[node_id].first;
    let fname = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
    if base >= 0 && db.nodes[base].ty_kind == TyKind.Enum {
        let esym = db.nodes[base].ty_sym;
        if esym >= 0 { write_lean_sym_ident(db, esym, sym_has_emitted_ns_collision(db, st, esym), out); }
        else { write_lean_ident(out, text_of(db, db.nodes[base].span)); }
        out.append(".");
        write_lean_member_ident(out, fname);
        return;
    }
    if base >= 0 && is_slice_or_buf_ty(db.nodes[base].ty_kind) && fname == "len" {
        if paren { out.append("("); }
        out.append("Hiss.len ");
        write_inline_expr(db, st, base, out, true);
        if paren { out.append(")"); }
        return;
    }
    write_inline_expr(db, st, base, out, true);
    out.append(".");
    write_lean_member_ident(out, fname);
}

// The Hiss conversion of a cast or an implicit conversion (goose_spec.md
// §6.3) from `src` to `dst`: Hiss.cast between integers, castChecked for a
// debug `as`; to a float never checked, from one checked as an integer is.
fn conv_fn_name(src: TyKind, dst: TyKind, checked: bool) -> const u8[:] {
    if is_float_ty(dst) { return if is_float_ty(src) { "Hiss.floatCast" } else { "Hiss.intToFloat" }; }
    if is_float_ty(src) { return if checked { "Hiss.floatToIntChecked" } else { "Hiss.floatToInt" }; }
    return if checked { "Hiss.castChecked" } else { "Hiss.cast" };
}

// Whether a cast's operand gets its own type written: an integer one Lean
// cannot infer (`255 % (1 << k) as! u8`: Hiss.cast, emod and shl are
// polymorphic, so the literals' type would be open), and any float one, so
// a float literal's type is never open either.
fn cast_operand_ascribed(db: const CompilerDb&, lhs: i32, src_ty: TyKind) -> bool {
    return is_float_ty(src_ty) || (is_int_ty(src_ty) && !int_expr_types_itself(db, lhs));
}

// The Lean type a cast's target is written as: the scalar the sema took it
// for, an alias's too (alias_target_desc), else as written.
fn cast_target_name(db: const CompilerDb&, node_id: i32) -> const u8[:] {
    let dst = db.nodes[node_id].ty_kind;
    return if is_scalar_ty_kind(dst) { lean_ty_kind_name(dst) } else { lean_scalar_type(text_of(db, db.nodes[node_id].aux_span)) };
}

fn write_cast_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
) {
    let lhs = db.nodes[node_id].first;
    let target_name = cast_target_name(db, node_id);
    let dst = db.nodes[node_id].ty_kind;
    let lk = if lhs >= 0 { db.nodes[lhs].kind } else { AstKind.Ident };
    // A literal is written at the target type: a number nearest its value
    // (`16777217 as f32`, `0.1 as f32` rounded once).
    if lk == AstKind.IntLit || lk == AstKind.CharLit || (lk == AstKind.FloatLit && is_float_ty(dst)) {
        out.append("(");
        write_expr_atom(db, lhs, out);
        out.append(" : ");
        out.append(target_name);
        out.append(")");
        return;
    }
    // An untyped literal expression is an i64 in Goose.
    let src_ty = if db.nodes[lhs].ty_kind == TyKind.IntLit { TyKind.I64 } else { db.nodes[lhs].ty_kind };
    let ascribe = cast_operand_ascribed(db, lhs, src_ty);
    let checked = st.debug_mode && db.nodes[node_id].cast_mode == CastMode.CheckedAs && !is_float_ty(dst);
    out.append(if checked { "(← (" } else { "(" });
    out.append(conv_fn_name(src_ty, dst, checked));
    out.append(" ");
    write_cast_operand_inline(db, st, lhs, ascribe, src_ty, out);
    out.append(if checked { " : Res " } else { " : " });
    out.append(target_name);
    out.append(if checked { "))" } else { ")" });
}

fn write_cast_operand_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    lhs:     i32,
    ascribe: bool,
    src_ty:  TyKind,
    out:     u8[>..]&,
) {
    if !ascribe {
        write_inline_expr(db, st, lhs, out, true);
        return;
    }
    out.append("(");
    write_inline_expr(db, st, lhs, out, true);
    out.append(" : ");
    out.append(lean_ty_kind_name(src_ty));
    out.append(")");
}

// Whether Lean infers an integer expression's type from the expression
// itself: a leaf with a type of its own decides it. A literal does not; of
// a shift only the left operand counts, Hiss.shl's result having its type;
// an operand the sema casts (coerce_ty) is typed by the cast.
recursive fn int_expr_types_itself(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return true; }
    if is_int_ty(db.nodes[node_id].coerce_ty) { return true; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.IntLit || k == AstKind.CharLit { return false; }
    let a = db.nodes[node_id].first;
    if k == AstKind.UnaryExpr { return int_expr_types_itself(db, a); }
    if k == AstKind.BinaryExpr {
        let b = if a >= 0 { db.nodes[a].next } else { -1 };
        let op = db.nodes[node_id].op_tok;
        if op == TOK_SHL || op == TOK_SHR { return int_expr_types_itself(db, a); }
        return int_expr_types_itself(db, a) || int_expr_types_itself(db, b);
    }
    if k == AstKind.IfExpr {
        let then_n = if a >= 0 { db.nodes[a].next } else { -1 };
        let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
        return int_expr_types_itself(db, then_n) || int_expr_types_itself(db, else_n);
    }
    if k == AstKind.BlockExpr {
        let inner = unwrap_single_block_expr(db, a);
        return int_expr_types_itself(db, inner);
    }
    return true;
}

fn write_bin_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
    paren:   bool,
) {
    let op = db.nodes[node_id].op_tok;
    let lhs = db.nodes[node_id].first;
    let rhs = if lhs >= 0 { db.nodes[lhs].next } else { -1 };
    let dbg_fn = if st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
        debug_bin_helper(op)
    } else {
        ""
    };
    if dbg_fn.len > 0 {
        out.append("(← ");
        out.append(dbg_fn);
        out.append(" ");
        write_inline_expr(db, st, lhs, out, true);
        out.append(" ");
        write_inline_expr(db, st, rhs, out, true);
        out.append(")");
        return;
    }
    // Float `/` is IEEE division and `%` C's fmod; neither aborts
    // (goose_spec.md §6.1).
    let is_flt = is_float_ty(db.nodes[node_id].ty_kind);
    if is_flt && op == TOK_DIV {
        if paren { out.append("("); }
        write_inline_expr(db, st, lhs, out, true);
        out.append(" / ");
        write_inline_expr(db, st, rhs, out, true);
        if paren { out.append(")"); }
        return;
    }
    if op == TOK_DIV || op == TOK_MOD {
        out.append(if is_flt { "(Hiss.fmod " } else if op == TOK_DIV { "(← Hiss.div " } else { "(← Hiss.emod " });
        write_inline_expr(db, st, lhs, out, true);
        out.append(" ");
        write_inline_expr(db, st, rhs, out, true);
        out.append(")");
        return;
    }
    if op == TOK_SHL || op == TOK_SHR {
        if paren { out.append("("); }
        out.append(if op == TOK_SHL { "Hiss.shl " } else { "Hiss.shr " });
        write_inline_expr(db, st, lhs, out, true);
        out.append(" ");
        write_inline_expr(db, st, rhs, out, true);
        if paren { out.append(")"); }
        return;
    }
    if paren { out.append("("); }
    // A comparison of untyped integer constants compares them as i64 (or
    // u64, goose_spec.md §3.1); unascribed, Lean takes them for Nat, which
    // does not wrap (`(1 << 63) < 0` is true in Goose).
    let untyped_cmp = is_cmp_tok(op) && is_int_or_lit(db.nodes[lhs].ty_kind)
        && !int_expr_types_itself(db, lhs) && !int_expr_types_itself(db, rhs);
    if untyped_cmp { out.append("("); }
    write_inline_expr(db, st, lhs, out, true);
    if untyped_cmp {
        out.append(" : ");
        out.append(if int_const_is_u64(db, lhs) || int_const_is_u64(db, rhs) { "UInt64" } else { "Int64" });
        out.append(")");
    }
    if !write_lean_bin_op_checked(out, op) {
        out.append(" «unsupported_op» ");
    }
    write_inline_expr(db, st, rhs, out, true);
    if paren { out.append(")"); }
}

fn write_plan_ident(db: const CompilerDb&, st: const AnalysisState&, pidx: i32, out: u8[>..]&) {
    let p = st.plans[pidx];
    let ns_col = fn_has_emitted_ns_collision(db, st, p.fn_sym);
    write_mangled_fn_ident(db, p.fn_node, p.fn_sym, p.mangle_arity, p.mangle_types, ns_col, out);
}

// The default of the parameter at index `i` of a call to plan `pidx` when
// the call leaves it out (goose_spec.md §7.1), or -1.
fn left_out_default_at(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, pidx: i32, i: i32) -> i32 {
    guard pidx >= 0 && pidx < st.plans.len && i >= count_call_args(db, node_id) else { return -1; }
    var p = db.nodes[st.plans[pidx].fn_node].first;
    var pi: i32 = 0;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len else { break; }
        if db.nodes[p].kind == AstKind.ParamDecl {
            if pi == i { return db.nodes[p].first; }
            pi = inc_i32(pi);
        }
        p = db.nodes[p].next;
    }
    return -1;
}

// The defaults a call leaves to the callee's parameters, after the written
// arguments: values walk_left_out_defaults lets through go inline.
fn write_default_args(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, pidx: i32, out: u8[>..]&) {
    guard pidx >= 0 && pidx < st.plans.len else { return; }
    let total = count_fn_params(db, st.plans[pidx].fn_node);
    var i = count_call_args(db, node_id);
    for step in db.nodes.len {
        guard i < total else { break; }
        let def_n = left_out_default_at(db, st, node_id, pidx, i);
        if def_n >= 0 {
            out.append(" ");
            write_inline_expr(db, st, def_n, out, true);
        }
        i = inc_i32(i);
    }
}

// Goose's `copy(x)` (goose_spec.md §4.1, §12), a fresh copy of a value: in
// Lean, where no value is shared, the value itself. Its argument, or -1.
fn copy_builtin_arg(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> i32 {
    guard db.nodes[node_id].kind == AstKind.CallExpr else { return -1; }
    guard strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[node_id].span))) == "copy" else { return -1; }
    let arg = db.nodes[node_id].first;
    guard arg >= 0 && db.nodes[arg].next < 0 && find_plan_by_node(db, st, node_id) < 0 else { return -1; }
    return arg;
}

fn write_call_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
    paren:   bool,
) {
    let copied = copy_builtin_arg(db, st, node_id);
    if copied >= 0 {
        write_inline_expr(db, st, copied, out, paren);
        return;
    }
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let is_assert = name == "assert" && db.nodes[node_id].kind == AstKind.CallExpr;
    let pidx = find_plan_by_node(db, st, node_id);
    if is_io_builtin_call(db, node_id, pidx, "str") {
        write_str_inline(db, st, node_id, out);
        return;
    }
    if is_io_builtin_call(db, node_id, pidx, "exit") {
        out.append("(← ");
        out.append(exit_call_prefix());
        write_inline_expr(db, st, db.nodes[node_id].first, out, false);
        out.append(exit_call_suffix(db, node_id));
        out.append(")");
        return;
    }
    let is_ext = pidx >= 0 && pidx < st.plans.len
        && (db.nodes[st.plans[pidx].fn_node].flags & FN_FLAG_EXTERN) != 0;
    let bname = if db.nodes[node_id].kind == AstKind.CallExpr && (pidx < 0 || is_ext) {
        lean_scalar_builtin_name(name)
    } else {
        ""
    };
    let is_mon_builtin = is_assert || bname == "Hiss.div_euclid" || bname == "Hiss.rem" || bname == "Hiss.abort";
    let monadic = is_mon_builtin || (bname.len == 0 && is_abort_callee_node(db, st, node_id));
    let first = is_first_of_pair(db, node_id, bname);
    if monadic { out.append("(← "); } else if paren || first { out.append("("); }
    if is_assert {
        out.append("Hiss.assert");
    } else if bname.len > 0 {
        out.append(bname);
    } else if pidx >= 0 && pidx < st.plans.len {
        write_plan_ident(db, st, pidx, out);
    } else {
        write_lean_ident(out, name);
    }
    var child = if is_abort_builtin_call(db, st, node_id, pidx) { -1 } else { db.nodes[node_id].first };
    var ai: i32 = 0;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        out.append(" ");
        let cap = call_arg_fit_cap(db, st, node_id, child, ai);
        if cap >= 0 {
            write_fit_open(out);
            write_inline_expr(db, st, child, out, false);
            write_fit_close(out, cap);
        } else {
            write_inline_expr(db, st, child, out, true);
        }
        ai = inc_i32(ai);
        child = db.nodes[child].next;
    }
    if !is_assert && bname.len == 0 { write_default_args(db, st, node_id, pidx, out); }
    if monadic || paren || first { out.append(")"); }
    if first { out.append(".1"); }
}

// Whether a call writes the builtin `read_u64le`, whose Hiss model gives
// both of its results (`UInt64 × Bool`), where Goose takes the first
// (call_gives_all_results): `(Hiss.read_u64le b 0).1`.
fn is_first_of_pair(db: const CompilerDb&, node_id: i32, bname: const u8[:]) -> bool {
    return bname == "Hiss.read_u64le" && !call_gives_all_results(db, node_id);
}

fn slice_bound_nodes(db: const CompilerDb&, node_id: i32) -> i32, i32, i32 {
    let flags = db.nodes[node_id].flags;
    let base = db.nodes[node_id].first;
    let c1 = if base >= 0 { db.nodes[base].next } else { -1 };
    let lo_n = if (flags & SLICE_FLAG_HAS_LO) != 0 { c1 } else { -1 };
    let hi_n = if (flags & SLICE_FLAG_HAS_HI) != 0 {
        if (flags & SLICE_FLAG_HAS_LO) != 0 { if c1 >= 0 { db.nodes[c1].next } else { -1 } } else { c1 }
    } else {
        -1
    };
    return base, lo_n, hi_n;
}

fn write_slice_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
) {
    let flags = db.nodes[node_id].flags;
    let base, lo_n, hi_n = slice_bound_nodes(db, node_id);
    out.append("(← Hiss.slice ");
    write_inline_expr(db, st, base, out, true);
    out.append(" ");
    if lo_n >= 0 {
        if (flags & SLICE_FLAG_NEG_LO) != 0 {
            out.append("((Hiss.len ");
            write_inline_expr(db, st, base, out, true);
            out.append(") - ");
            write_inline_expr(db, st, lo_n, out, true);
            out.append(")");
        } else {
            write_inline_expr(db, st, lo_n, out, true);
        }
    } else {
        out.append("0");
    }
    out.append(" ");
    if hi_n >= 0 {
        if (flags & SLICE_FLAG_NEG_HI) != 0 {
            out.append("((Hiss.len ");
            write_inline_expr(db, st, base, out, true);
            out.append(") - ");
            write_inline_expr(db, st, hi_n, out, true);
            out.append(")");
        } else {
            write_inline_expr(db, st, hi_n, out, true);
        }
    } else {
        out.append("(Hiss.len ");
        write_inline_expr(db, st, base, out, true);
        out.append(")");
    }
    out.append(")");
}

fn is_pure_enum_match(db: const CompilerDb&, match_id: i32, scrut_sym: i32) -> bool {
    guard scrut_sym >= 0 && scrut_sym < db.symbols.len && db.symbols[scrut_sym].kind == SymKind.EnumSym else {
        return false;
    }
    let scrut = db.nodes[match_id].first;
    guard scrut >= 0 && scrut < db.nodes.len else { return false; }
    var arm = db.nodes[scrut].next;
    var count: i32 = 0;
    for step in db.nodes.len {
        guard arm >= 0 && arm < db.nodes.len else { break; }
        count = inc_i32(count);
        var rest = trim_ascii_ws(text_of(db, db.nodes[arm].span));
        if rest != "_" {
            for pstep in inc_i64(rest.len) {
                let part, tail, has_comma = split_match_pat(rest);
                let p = strip_ns_prefix(part);
                let vname = if slice_find(p, ".") >= 0 {
                    let _, after_dot, _ = split_at_str(p, ".");
                    trim_ascii_ws(after_dot)
                } else {
                    p
                };
                if vname != "_" && !arm_has_variant_binder(db, arm) && !enum_has_variant(db, scrut_sym, vname) {
                    return false;
                }
                if !has_comma { break; }
                rest = tail;
            }
        }
        arm = db.nodes[arm].next;
    }
    return count > 0;
}

fn is_pure_lit_pat_item(p: const u8[:]) -> bool {
    guard p.len > 0 else { return false; }
    if p == "_" { return true; }
    if p[0] == '\'' { return true; }
    if slice_find(p, "..") >= 0 { return false; }
    return p[0] >= '0' && p[0] <= '9';
}

fn is_pure_literal_match(db: const CompilerDb&, match_id: i32, need_wildcard: bool) -> bool {
    let scrut = db.nodes[match_id].first;
    guard scrut >= 0 && scrut < db.nodes.len else { return false; }
    var arm = db.nodes[scrut].next;
    var count: i32 = 0;
    var last_wild = false;
    for step in db.nodes.len {
        guard arm >= 0 && arm < db.nodes.len else { break; }
        count = inc_i32(count);
        var rest = trim_ascii_ws(text_of(db, db.nodes[arm].span));
        last_wild = rest == "_";
        if !last_wild {
            for pstep in inc_i64(rest.len) {
                let part, tail, has_comma = split_match_pat(rest);
                if !is_pure_lit_pat_item(trim_ascii_ws(part)) { return false; }
                if !has_comma { break; }
                rest = tail;
            }
        }
        arm = db.nodes[arm].next;
    }
    return count > 0 && (!need_wildcard || last_wild);
}

fn write_lean_match_pat_list(
    db:        const CompilerDb&,
    st:        const AnalysisState&,
    scrut_sym: i32,
    file_id:   i32,
    pat_raw:   const u8[:],
    out:       u8[>..]&,
) {
    var rest = trim_ascii_ws(pat_raw);
    if rest == "_" {
        out.append("_");
        return;
    }
    var first = true;
    for pstep in inc_i64(rest.len) {
        let part, tail, has_comma = split_match_pat(rest);
        let p = trim_ascii_ws(part);
        if p.len > 0 {
            if !first { out.append(" | "); }
            write_one_match_pat(db, st, scrut_sym, file_id, p, out);
            if variant_has_payload(db, scrut_sym, p) { out.append(" .."); }
            first = false;
        }
        if !has_comma { break; }
        rest = tail;
    }
}

// Whether a variant of the scrutinee's enum has a payload, whose fields a
// Lean pattern must match (`Shape.Circle ..`).
fn variant_has_payload(db: const CompilerDb&, scrut_sym: i32, pat: const u8[:]) -> bool {
    guard scrut_sym >= 0 && scrut_sym < db.symbols.len && db.symbols[scrut_sym].kind == SymKind.EnumSym else { return false; }
    let p = strip_ns_prefix(trim_ascii_ws(pat));
    let ename, after_dot, has_dot = split_at_str(p, ".");
    let vname = if has_dot { trim_ascii_ws(after_dot) } else { trim_ascii_ws(ename) };
    var v = db.nodes[db.symbols[scrut_sym].decl_node].first;
    for step in db.nodes.len {
        guard v >= 0 && v < db.nodes.len else { break; }
        if trim_ascii_ws(text_of(db, db.nodes[v].span)) == vname {
            return db.nodes[v].first >= 0 || trim_ascii_ws(text_of(db, db.nodes[v].aux_span)).len > 0;
        }
        v = db.nodes[v].next;
    }
    return false;
}

fn write_lean_arm_pat(db: const CompilerDb&, st: const AnalysisState&, scrut_sym: i32, arm_id: i32, out: u8[>..]&) {
    let arm_sp = db.nodes[arm_id].span;
    if arm_has_variant_binder(db, arm_id) {
        // The binder is unused (check_arm_binder skips an arm that uses it).
        let pat_id = db.nodes[arm_id].extra_start;
        let vname = trim_ascii_ws(text_of(db, db.nodes[pat_id].span));
        write_one_match_pat(db, st, scrut_sym, arm_sp.file_id, vname, out);
        if variant_has_payload(db, scrut_sym, vname) { out.append(" .."); }
        return;
    }
    write_lean_match_pat_list(db, st, scrut_sym, arm_sp.file_id, text_of(db, arm_sp), out);
}

fn unwrap_single_block_expr(db: const CompilerDb&, node_id: i32) -> i32 {
    if node_id >= 0 && node_id < db.nodes.len && db.nodes[node_id].kind == AstKind.Block {
        let first = db.nodes[node_id].first;
        if first >= 0 && db.nodes[first].next < 0 {
            return first;
        }
    }
    return node_id;
}

fn write_match_scrut_buf(db: const CompilerDb&, scrut: i32, out: u8[>..]&) {
    if db.nodes[scrut].kind == AstKind.Ident {
        write_lean_ident(out, text_of(db, db.nodes[scrut].span));
        return;
    }
    out.append("_m");
}

fn write_native_match_expr(
    db:        const CompilerDb&,
    st:        const AnalysisState&,
    scrut:     i32,
    scrut_sym: i32,
    arm_count: i32,
    pure_enum: bool,
    out:       u8[>..]&,
) {
    out.append("(match ");
    write_inline_expr(db, st, scrut, out, true);
    out.append(" with");
    var arm = db.nodes[scrut].next;
    for idx in arm_count {
        guard arm >= 0 && arm < db.nodes.len else { break; }
        let body = unwrap_single_block_expr(db, db.nodes[arm].first);
        let stop_wild = !pure_enum && (is_pat_node_wild(db, arm) || inc_i32(idx) == arm_count);
        out.append("\n  | ");
        if stop_wild { out.append("_"); }
        else { write_lean_arm_pat(db, st, scrut_sym, arm, out); }
        out.append(" => ");
        write_inline_expr(db, st, body, out, false);
        if stop_wild { break; }
        arm = db.nodes[arm].next;
    }
    out.append(")");
}

fn write_do_match_expr(
    db:        const CompilerDb&,
    st:        const AnalysisState&,
    scrut:     i32,
    scrut_sym: i32,
    arm_count: i32,
    out:       u8[>..]&,
) {
    out.append("(Id.run do\n");
    if db.nodes[scrut].kind != AstKind.Ident {
        out.append("  let _m := ");
        write_inline_expr(db, st, scrut, out, false);
        out.append("\n");
    }
    var arm = db.nodes[scrut].next;
    var emitted_ret = false;
    for idx in arm_count {
        guard arm >= 0 && arm < db.nodes.len else { break; }
        let body = unwrap_single_block_expr(db, db.nodes[arm].first);
        if is_pat_node_wild(db, arm) || inc_i32(idx) == arm_count {
            out.append("  return ");
            write_inline_expr(db, st, body, out, false);
            out.append("\n");
            emitted_ret = true;
            break;
        }
        out.append("  if ");
        {
            var sbuf: u8[>..] = [];
            write_match_scrut_buf(db, scrut, sbuf);
            write_arm_pat_cond(db, st, scrut_sym, sbuf[..], arm, out, db.nodes[scrut].ty_kind);
        }
        out.append(" then return ");
        write_inline_expr(db, st, body, out, false);
        out.append("\n");
        arm = db.nodes[arm].next;
    }
    if !emitted_ret { out.append("  return default\n"); }
    out.append(")");
}

fn write_chain_match_expr(
    db:        const CompilerDb&,
    st:        const AnalysisState&,
    scrut:     i32,
    scrut_sym: i32,
    arm_count: i32,
    out:       u8[>..]&,
) {
    out.append("(");
    if db.nodes[scrut].kind != AstKind.Ident {
        out.append("let _m := ");
        write_inline_expr(db, st, scrut, out, false);
        out.append("; ");
    }
    var arm = db.nodes[scrut].next;
    var emitted_else = false;
    for idx in arm_count {
        guard arm >= 0 && arm < db.nodes.len else { break; }
        let body = unwrap_single_block_expr(db, db.nodes[arm].first);
        if is_pat_node_wild(db, arm) || inc_i32(idx) == arm_count {
            write_inline_expr(db, st, body, out, false);
            emitted_else = true;
            break;
        }
        out.append("if ");
        {
            var sbuf: u8[>..] = [];
            write_match_scrut_buf(db, scrut, sbuf);
            write_arm_pat_cond(db, st, scrut_sym, sbuf[..], arm, out, db.nodes[scrut].ty_kind);
        }
        out.append(" then ");
        write_inline_expr(db, st, body, out, false);
        out.append(" else ");
        arm = db.nodes[arm].next;
    }
    if !emitted_else { out.append("default"); }
    out.append(")");
}

recursive fn write_match_expr_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
) {
    let scrut = db.nodes[node_id].first;
    guard scrut >= 0 && scrut < db.nodes.len else { out.append("0"); return; }
    let scrut_sym = if db.nodes[scrut].ty_kind == TyKind.Enum { db.nodes[scrut].ty_sym } else { -1 };
    var arm_count: i32 = 0;
    var ac = db.nodes[scrut].next;
    for step in db.nodes.len {
        guard ac >= 0 && ac < db.nodes.len else { break; }
        arm_count = inc_i32(arm_count);
        ac = db.nodes[ac].next;
    }
    let is_bool = db.nodes[node_id].ty_kind == TyKind.Bool;
    if is_bool { out.append("("); }
    let pure_enum = is_pure_enum_match(db, node_id, scrut_sym);
    if pure_enum || (arm_count > 16 && is_pure_literal_match(db, node_id, false)) {
        write_native_match_expr(db, st, scrut, scrut_sym, arm_count, pure_enum, out);
    } else if arm_count > 16 {
        write_do_match_expr(db, st, scrut, scrut_sym, arm_count, out);
    } else {
        write_chain_match_expr(db, st, scrut, scrut_sym, arm_count, out);
    }
    if is_bool { out.append(" : Bool)"); }
}

fn write_unary_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
    paren:   bool,
) {
    let op = db.nodes[node_id].op_tok;
    let sub = db.nodes[node_id].first;
    let sub_k = if sub >= 0 { db.nodes[sub].kind } else { AstKind.Ident };
    if op == TOK_MINUS && st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) && sub_k != AstKind.IntLit {
        out.append("(← Hiss.negChecked ");
        write_inline_expr(db, st, sub, out, true);
        out.append(")");
        return;
    }
    // `&x` reads `x`: a Lean value is a copy, and check_reference_binding
    // refuses writes through one. It was written `~~~x`, the complement.
    if op == TOK_AMP {
        write_inline_expr(db, st, sub, out, paren);
        return;
    }
    if paren { out.append("("); }
    out.append(if op == TOK_MINUS { "-" } else if op == TOK_BANG { "!" } else { "~~~" });
    if op == TOK_TILDE && (sub_k == AstKind.IntLit || sub_k == AstKind.CharLit) {
        out.append("(");
        write_expr_atom(db, sub, out);
        let tk = db.nodes[node_id].ty_kind;
        out.append(" : ");
        out.append(if is_int_ty(tk) { lean_ty_kind_name(tk) } else { "Int64" });
        out.append(")");
    } else {
        write_inline_expr(db, st, sub, out, true);
    }
    if paren { out.append(")"); }
}

// An array literal the sema typed by its elements, no destination naming
// its type (goose_spec.md §4.2): Lean would make its numerals Nat, so the
// type is written unless an element has one of its own.
fn array_lit_needs_ascription(db: const CompilerDb&, node_id: i32) -> bool {
    guard (db.nodes[node_id].flags & ARRAY_LIT_FLAG_SELF_TY) != 0 else { return false; }
    let ek = db.nodes[node_id].elem_ty;
    if is_float_ty(ek) { return true; }
    guard is_int_ty(ek) else { return false; }
    let repeat = (db.nodes[node_id].flags & ARRAY_LIT_FLAG_REPEAT) != 0;
    var cur = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if int_expr_types_itself(db, cur) { return false; }
        if repeat { break; }
        cur = db.nodes[cur].next;
    }
    return true;
}

fn write_array_lit_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
) {
    let ascribe = array_lit_needs_ascription(db, node_id);
    if ascribe { out.append("("); }
    write_array_lit_elems(db, st, node_id, out);
    if ascribe {
        out.append(" : Array ");
        out.append(lean_ty_kind_name(db.nodes[node_id].elem_ty));
        out.append(")");
    }
}

// `[v; n]` up to its value: `(Array.replicate n`. The count is a constant
// expression (goose_spec.md §4.2), so nothing in it is lowered.
fn write_replicate_head(db: const CompilerDb&, st: const AnalysisState&, cnt_n: i32, out: u8[>..]&) {
    out.append("(Array.replicate ");
    if cnt_n >= 0 && db.nodes[cnt_n].kind == AstKind.IntLit {
        write_expr_atom(db, cnt_n, out);
    } else {
        out.append("(");
        write_inline_expr(db, st, cnt_n, out, false);
        out.append(")");
        let ctk = if cnt_n >= 0 { db.nodes[cnt_n].ty_kind } else { TyKind.I64 };
        write_count_nat_suffix(ctk, out);
    }
}

fn write_array_lit_elems(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
) {
    if (db.nodes[node_id].flags & ARRAY_LIT_FLAG_REPEAT) != 0 {
        let val_n = db.nodes[node_id].first;
        write_replicate_head(db, st, db.nodes[val_n].next, out);
        out.append(" (");
        write_inline_expr(db, st, val_n, out, false);
        out.append("))");
        return;
    }
    out.append("#[");
    var cur = db.nodes[node_id].first;
    var first = true;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if !first { out.append(", "); }
        write_inline_expr(db, st, cur, out, false);
        first = false;
        cur = db.nodes[cur].next;
    }
    out.append("]");
}

fn write_if_expr_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
) {
    let cond_n = db.nodes[node_id].first;
    let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
    let is_bool = db.nodes[node_id].ty_kind == TyKind.Bool;
    let has_rel = (then_n >= 0 && db.nodes[then_n].kind == AstKind.BinaryExpr && is_relational_op(db.nodes[then_n].op_tok))
        || (else_n >= 0 && db.nodes[else_n].kind == AstKind.BinaryExpr && is_relational_op(db.nodes[else_n].op_tok));
    out.append("(if ");
    write_inline_expr(db, st, cond_n, out, false);
    out.append(" then ");
    write_inline_expr(db, st, then_n, out, false);
    out.append(" else ");
    write_inline_expr(db, st, else_n, out, false);
    if is_bool && has_rel { out.append(" : Bool)"); } else { out.append(")"); }
}

recursive fn write_inline_raw(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
    paren:   bool,
) {
    let k = db.nodes[node_id].kind;
    if k == AstKind.BinaryExpr { write_bin_inline(db, st, node_id, out, paren); return; }
    if k == AstKind.UnaryExpr { write_unary_inline(db, st, node_id, out, paren); return; }
    if k == AstKind.CastExpr { write_cast_inline(db, st, node_id, out); return; }
    if k == AstKind.FieldExpr { write_field_inline(db, st, node_id, out, paren); return; }
    if k == AstKind.IndexExpr {
        let base = db.nodes[node_id].first;
        let idx = if base >= 0 { db.nodes[base].next } else { -1 };
        out.append("(← Hiss.get ");
        write_inline_expr(db, st, base, out, true);
        out.append(" ");
        write_inline_expr(db, st, idx, out, true);
        out.append(")");
        return;
    }
    if k == AstKind.SliceExpr { write_slice_inline(db, st, node_id, out); return; }
    if k == AstKind.MatchStmt { write_match_expr_inline(db, st, node_id, out); return; }
    if k == AstKind.StructLit { write_struct_lit_inline(db, st, node_id, out); return; }
    if k == AstKind.ArrayLit && db.nodes[node_id].first >= 0 {
        write_array_lit_inline(db, st, node_id, out);
        return;
    }
    if k == AstKind.IfExpr { write_if_expr_inline(db, st, node_id, out); return; }
    if k == AstKind.BlockExpr {
        let inner = unwrap_single_block_expr(db, db.nodes[node_id].first);
        if inner >= 0 { write_inline_expr(db, st, inner, out, paren); return; }
    }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        write_call_inline(db, st, node_id, out, paren);
        return;
    }
    if k == AstKind.Ident {
        if write_default_call_sym(db, st, node_id, out) { return; }
        let rsym = db.nodes[node_id].ref_sym;
        if rsym >= 0 && rsym < db.symbols.len && db.symbols[rsym].kind == SymKind.ConstSym && !db.symbols[rsym].is_var {
            write_const_at(db, st, rsym, db.nodes[node_id].ty_kind, out);
            return;
        }
        let sp = db.nodes[node_id].span;
        let sid = find_symbol_in_file(db, sp.file_id, trim_ascii_ws(text_of(db, sp)));
        if sid >= 0 && sid < db.symbols.len && db.symbols[sid].kind == SymKind.ConstSym && !db.symbols[sid].is_var {
            write_const_at(db, st, sid, db.nodes[node_id].ty_kind, out);
            return;
        }
    }
    write_expr_atom(db, node_id, out);
}

recursive fn write_inline_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
    paren:   bool,
) {
    guard node_id >= 0 && node_id < db.nodes.len else { out.append("0"); return; }
    let cty = db.nodes[node_id].coerce_ty;
    if cty != TyKind.Unknown && is_int_ty(cty) {
        out.append("(Hiss.cast ");
        write_inline_raw(db, st, node_id, out, true);
        out.append(" : ");
        out.append(lean_ty_kind_name(cty));
        out.append(")");
        return;
    }
    if is_float_ty(cty) && cty != db.nodes[node_id].ty_kind {
        write_float_conv_inline(db, st, node_id, cty, out);
        return;
    }
    write_inline_raw(db, st, node_id, out, paren);
}

// An integer or f32 operand converted to a float type where it meets one
// (goose_spec.md §6.3): `(n - 4) / 36.0` divides `n - 4` as an f64.
recursive fn write_float_conv_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    cty:     TyKind,
    out:     u8[>..]&,
) {
    let src = db.nodes[node_id].ty_kind;
    out.append("(");
    out.append(conv_fn_name(src, cty, false));
    out.append(" ");
    if is_int_ty(src) && !int_expr_types_itself(db, node_id) {
        out.append("(");
        write_inline_raw(db, st, node_id, out, true);
        out.append(" : ");
        out.append(lean_ty_kind_name(src));
        out.append(")");
    } else {
        write_inline_raw(db, st, node_id, out, true);
    }
    out.append(" : ");
    out.append(lean_ty_kind_name(cty));
    out.append(")");
}

fn bapp<B>(ec: EmitCtx&, dst: B&, src: const u8[:]) {
    if src.len > dst.cap - dst.len {
        ec.buf_overflow = true;
    }
    for b in src {
        if dst.len < dst.cap {
            dst.push(b);
        }
    }
}

fn write_tmp_name(ec: EmitCtx&, dst: u8[..64]&) {
    dst.clear();
    dst.push('_');
    dst.push('h');
    var n = ec.tmp_counter;
    ec.tmp_counter = inc_i32(ec.tmp_counter);
    if n == 0 {
        dst.push('0');
        return;
    }
    var rev: u8[..16] = [];
    for step in 12 {
        guard n > 0 else { break; }
        let d = (n % 10) as u8;
        rev.push('0' + d);
        n = n / 10;
    }
    for step in rev.len {
        let idx = sub_i64(dec_i64(rev.len), step);
        if dst.len < dst.cap {
            dst.push(rev[idx]);
        } else {
            ec.buf_overflow = true;
        }
    }
}

// write_lean_ident into a bounded buffer.
fn bapp_lean_ident<B>(ec: EmitCtx&, dst: B&, name: const u8[:]) {
    let t = strip_ns_prefix(name);
    if is_lean_reserved_name(t) {
        bapp(ec, dst, t);
        bapp(ec, dst, "'");
        return;
    }
    if is_lean_keyword(t) {
        bapp(ec, dst, "«");
        bapp(ec, dst, t);
        bapp(ec, dst, "»");
        return;
    }
    bapp(ec, dst, t);
}

// Whether a value the emitter wrote is one of its temporaries (`_h3`),
// which nothing writes once it is bound.
fn is_tmp_val(v: const u8[:]) -> bool {
    guard v.len > 2 && v[0] == '_' && v[1] == 'h' else { return false; }
    for i in sub_i64(v.len, 2) {
        let b = v[add_i64(i, 2)];
        if b < '0' || b > '9' { return false; }
    }
    return true;
}

// An operand Goose reads before `later` (and, with `chain`, the operands
// after it) run, that reads a variable one of them writes
// (operand_read_before_write; goose_spec.md §2): writes `let _hN := v`
// before their calls, puts `_hN` in `tmp` and returns true. A view
// (`is_view`) is read where it is used, as Goose reads it, and is left.
fn hold_operand(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    later:   i32,
    chain:   bool,
    is_view: bool,
    val:     const u8[:],
    depth:   i32,
    out:     u8[>..]&,
    tmp:     u8[..64]&,
) -> bool {
    guard !is_view && !is_tmp_val(val) && operand_read_before_write(db, st, node_id, later, chain) else { return false; }
    write_tmp_name(ec, tmp);
    write_indent(out, depth);
    out.append("let ");
    out.append(tmp[..]);
    out.append(" := ");
    out.append(val);
    out.append("\n");
    return true;
}

// hold_operand on a value in a bounded buffer, which then holds `_hN`.
fn hold_operand_buf(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    later:   i32,
    chain:   bool,
    is_view: bool,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..4096]&,
) {
    var tmp: u8[..64] = [];
    if hold_operand(db, st, ec, node_id, later, chain, is_view, val[..], depth, out, tmp) {
        val.clear();
        bapp(ec, val, tmp[..]);
    }
}

// hold_operand on a value in a growable buffer, which then holds `_hN`.
fn hold_operand_dyn(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    later:   i32,
    chain:   bool,
    is_view: bool,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[>..]&,
) {
    var tmp: u8[..64] = [];
    if hold_operand(db, st, ec, node_id, later, chain, is_view, val[..], depth, out, tmp) {
        val.clear();
        val.append(tmp[..]);
    }
}

// `(← Hiss.toBounded (v) k)`: a value a limited array `T[..k]` is built or
// assigned from, checked against its capacity (bounded_fit_cap), written
// around the value (write_fit_open, the value, write_fit_close).
fn write_fit_open(out: u8[>..]&) {
    out.append("(← Hiss.toBounded (");
}

fn write_fit_close(out: u8[>..]&, cap: i32) {
    out.append(") ");
    format_int(out, cap);
    out.append(")");
}

fn write_fit_check(out: u8[>..]&, val: const u8[:], cap: i32) {
    write_fit_open(out);
    out.append(val);
    write_fit_close(out, cap);
}

// The check of write_fit_check as a statement, `let _hN ← Hiss.toBounded
// (v) k`, where the value is lowered; `val` then holds `_hN`.
fn fit_lowered(ec: EmitCtx&, depth: i32, out: u8[>..]&, cap: i32, val: u8[..4096]&) {
    guard cap >= 0 else { return; }
    var act: u8[..4096] = [];
    bapp(ec, act, "Hiss.toBounded (");
    bapp(ec, act, val[..]);
    bapp(ec, act, ") ");
    var num: u8[>..] = [];
    format_int(num, cap);
    bapp(ec, act, num[..]);
    finish_lowered(out, ec, depth, act[..], val);
}

// fit_lowered on a value in a growable buffer.
fn fit_lowered_dyn(ec: EmitCtx&, depth: i32, out: u8[>..]&, cap: i32, val: u8[>..]&) {
    guard cap >= 0 else { return; }
    var tmp: u8[..64] = [];
    write_tmp_name(ec, tmp);
    write_indent(out, depth);
    out.append("let ");
    out.append(tmp[..]);
    out.append(" ← Hiss.toBounded (");
    out.append(val[..]);
    out.append(") ");
    format_int(out, cap);
    out.append("\n");
    val.clear();
    val.append(tmp[..]);
}

fn finish_lowered(
    out:    u8[>..]&,
    ec:     EmitCtx&,
    depth:  i32,
    action: const u8[:],
    val:    u8[..4096]&,
) {
    var tmp: u8[..64] = [];
    write_tmp_name(ec, tmp);
    write_indent(out, depth);
    out.append("let ");
    out.append(tmp[..]);
    out.append(" ← ");
    out.append(action);
    out.append("\n");
    val.clear();
    bapp(ec, val, tmp[..]);
}

recursive fn lower_short_circuit(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..4096]&,
) {
    let op = db.nodes[node_id].op_tok;
    let lhs = db.nodes[node_id].first;
    let rhs = if lhs >= 0 { db.nodes[lhs].next } else { -1 };
    var lv: u8[..4096] = [];
    lower_expr_buf(db, st, ec, lhs, depth, out, lv);
    var tmp: u8[..64] = [];
    write_tmp_name(ec, tmp);
    write_indent(out, depth);
    out.append("let ");
    out.append(tmp[..]);
    out.append(" ← if ");
    out.append(lv[..]);
    if op == TOK_ANDAND {
        out.append(" then do\n");
        var rv: u8[..4096] = [];
        lower_expr_buf(db, st, ec, rhs, add_i32(depth, 1), out, rv);
        write_indent(out, add_i32(depth, 1));
        out.append("pure (");
        out.append(rv[..]);
        out.append(" : Bool)\n");
        write_indent(out, depth);
        out.append("else pure false\n");
    } else {
        out.append(" then pure true else do\n");
        var rv: u8[..4096] = [];
        lower_expr_buf(db, st, ec, rhs, add_i32(depth, 1), out, rv);
        write_indent(out, add_i32(depth, 1));
        out.append("pure (");
        out.append(rv[..]);
        out.append(" : Bool)\n");
    }
    val.clear();
    bapp(ec, val, tmp[..]);
}

recursive fn lower_if_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..4096]&,
) {
    let cond_n = db.nodes[node_id].first;
    let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
    var cv: u8[..4096] = [];
    lower_expr_buf(db, st, ec, cond_n, depth, out, cv);
    var tmp: u8[..64] = [];
    write_tmp_name(ec, tmp);
    write_indent(out, depth);
    out.append("let ");
    out.append(tmp[..]);
    out.append(" ← if ");
    out.append(cv[..]);
    out.append(" then do\n");
    let is_bool = db.nodes[node_id].ty_kind == TyKind.Bool;
    var tv: u8[..4096] = [];
    lower_expr_buf(db, st, ec, then_n, add_i32(depth, 1), out, tv);
    write_indent(out, add_i32(depth, 1));
    out.append(if is_bool { "pure ((" } else { "pure (" });
    out.append(tv[..]);
    out.append(if is_bool { ") : Bool)\n" } else { ")\n" });
    write_indent(out, depth);
    out.append("else do\n");
    var ev: u8[..4096] = [];
    lower_expr_buf(db, st, ec, else_n, add_i32(depth, 1), out, ev);
    write_indent(out, add_i32(depth, 1));
    out.append(if is_bool { "pure ((" } else { "pure (" });
    out.append(ev[..]);
    out.append(if is_bool { ") : Bool)\n" } else { ")\n" });
    val.clear();
    bapp(ec, val, tmp[..]);
}

recursive fn lower_bin_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..4096]&,
) {
    let op = db.nodes[node_id].op_tok;
    if op == TOK_ANDAND || op == TOK_OROR {
        lower_short_circuit(db, st, ec, node_id, depth, out, val);
        return;
    }
    let lhs = db.nodes[node_id].first;
    let rhs = if lhs >= 0 { db.nodes[lhs].next } else { -1 };
    var lv: u8[..4096] = [];
    var rv: u8[..4096] = [];
    lower_expr_buf(db, st, ec, lhs, depth, out, lv);
    // An array operand is viewed (goose_spec.md §4.5); a scalar is read now.
    let lhs_view = lhs >= 0 && is_slice_or_buf_ty(db.nodes[lhs].ty_kind);
    hold_operand_buf(db, st, ec, lhs, rhs, false, lhs_view, depth, out, lv);
    lower_expr_buf(db, st, ec, rhs, depth, out, rv);
    let dbg_fn = if st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
        debug_bin_helper(op)
    } else {
        ""
    };
    let is_flt = is_float_ty(db.nodes[node_id].ty_kind);
    if is_flt && (op == TOK_DIV || op == TOK_MOD) {
        val.clear();
        bapp(ec, val, if op == TOK_DIV { "((" } else { "(Hiss.fmod (" });
        bapp(ec, val, lv[..]);
        bapp(ec, val, if op == TOK_DIV { ") / (" } else { ") (" });
        bapp(ec, val, rv[..]);
        bapp(ec, val, "))");
        return;
    }
    var act: u8[..4096] = [];
    if dbg_fn.len > 0 || op == TOK_DIV || op == TOK_MOD {
        if dbg_fn.len > 0 { bapp(ec, act, dbg_fn); }
        else { bapp(ec, act, if op == TOK_DIV { "Hiss.div" } else { "Hiss.emod" }); }
        bapp(ec, act, " (");
        bapp(ec, act, lv[..]);
        bapp(ec, act, ") (");
        bapp(ec, act, rv[..]);
        bapp(ec, act, ")");
        finish_lowered(out, ec, depth, act[..], val);
        return;
    }
    val.clear();
    if op == TOK_SHL || op == TOK_SHR {
        bapp(ec, val, if op == TOK_SHL { "(Hiss.shl (" } else { "(Hiss.shr (" });
        bapp(ec, val, lv[..]);
        bapp(ec, val, ") (");
        bapp(ec, val, rv[..]);
        bapp(ec, val, "))");
        return;
    }
    let is_rel = is_relational_op(op);
    bapp(ec, val, if is_rel { "(decide ((" } else { "((" });
    bapp(ec, val, lv[..]);
    bapp(ec, val, ")");
    var opb: u8[..16] = [];
    {
        var tmp_op: u8[>..] = [];
        if !write_lean_bin_op_checked(tmp_op, op) {
            ec_set_err(ec, "binary operator");
        }
        bapp(ec, opb, tmp_op[..]);
    }
    bapp(ec, val, opb[..]);
    bapp(ec, val, "(");
    bapp(ec, val, rv[..]);
    bapp(ec, val, if is_rel { ")))" } else { "))" });
}

fn collect_mut_ref_bindings_dyn(
    db:        const CompilerDb&,
    st:        const AnalysisState&,
    ec:        EmitCtx&,
    rhs:       i32,
    pidx:      i32,
    tmp_buf:   u8[>..]&,
    tmp_offs:  i32[>..]&,
    tmp_lens:  i32[>..]&,
    tgt_nodes: i32[>..]&,
) {
    let callee = st.plans[pidx];
    var pnode = db.nodes[callee.fn_node].first;
    var anode = db.nodes[rhs].first;
    for step in db.nodes.len {
        guard pnode >= 0 && anode >= 0 else { break; }
        if db.nodes[pnode].kind == AstKind.ParamDecl {
            let ptd = parse_type_desc(db, text_of(db, db.nodes[pnode].aux_span));
            if is_mut_ref_param(ptd) {
                var tb: u8[..64] = [];
                write_tmp_name(ec, tb);
                push_str_list(tmp_buf, tmp_offs, tmp_lens, tb[..]);
                tgt_nodes.push(anode);
            }
            pnode = db.nodes[pnode].next;
            anode = db.nodes[anode].next;
        } else {
            break;
        }
    }
}

fn write_call_target_buf(
    db:       const CompilerDb&,
    st:       const AnalysisState&,
    ec:       EmitCtx&,
    node_id:  i32,
    pidx:     i32,
    call_buf: u8[..4096]&,
) {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let is_ext = pidx >= 0 && pidx < st.plans.len
        && (db.nodes[st.plans[pidx].fn_node].flags & FN_FLAG_EXTERN) != 0;
    let bname = if (pidx < 0 || is_ext) && db.nodes[node_id].kind == AstKind.CallExpr {
        lean_scalar_builtin_name(name)
    } else {
        ""
    };
    if bname.len > 0 {
        bapp(ec, call_buf, bname);
    } else if pidx >= 0 && pidx < st.plans.len {
        var nb: u8[>..] = [];
        write_plan_ident(db, st, pidx, nb);
        bapp(ec, call_buf, nb[..]);
    } else {
        bapp_lean_ident(ec, call_buf, name);
    }
}

fn emit_lower_call_mut_ref(
    db:       const CompilerDb&,
    st:       const AnalysisState&,
    ec:       EmitCtx&,
    node_id:  i32,
    pidx:     i32,
    call_buf: const u8[:],
    depth:    i32,
    out:      u8[>..]&,
    val:      u8[..4096]&,
) {
    let callee = st.plans[pidx];
    var mr_buf:   u8[>..]  = [];
    var mr_offs:  i32[>..] = [];
    var mr_lens:  i32[>..] = [];
    var mr_nodes: i32[>..] = [];
    collect_mut_ref_bindings_dyn(db, st, ec, node_id, pidx, mr_buf, mr_offs, mr_lens, mr_nodes);
    var rt_buf:  u8[>..]  = [];
    var rt_offs: i32[>..] = [];
    var rt_lens: i32[>..] = [];
    if !callee.ret_is_void {
        for ri in callee.ret_count {
            var rt: u8[..64] = [];
            write_tmp_name(ec, rt);
            push_str_list(rt_buf, rt_offs, rt_lens, rt[..]);
        }
    }
    let total_outs = add_i32(callee.ret_count, mr_offs.len as i32);
    write_indent(out, depth);
    out.append("let ");
    if total_outs > 1 { out.append("("); }
    var first = true;
    for i in rt_offs.len {
        if !first { out.append(", "); }
        out.append(get_str_list(rt_buf[..], rt_offs[..], rt_lens[..], i));
        first = false;
    }
    for i in mr_offs.len {
        if !first { out.append(", "); }
        out.append(get_str_list(mr_buf[..], mr_offs[..], mr_lens[..], i));
        first = false;
    }
    if total_outs > 1 { out.append(")"); }
    out.append(if callee.may_abort { " ← " } else { " := " });
    out.append(call_buf);
    out.append("\n");
    for i in mr_offs.len {
        let an = mr_nodes[i];
        let tmp = get_str_list(mr_buf[..], mr_offs[..], mr_lens[..], i);
        if db.nodes[an].kind != AstKind.Ident {
            ec_set_err(ec, "non-identifier mutable ref arg in expression");
        }
        write_indent(out, depth);
        write_lean_ident(out, text_of(db, db.nodes[an].span));
        out.append(" := ");
        out.append(tmp);
        out.append("\n");
    }
    val.clear();
    if rt_offs.len > 0 {
        for i in rt_offs.len {
            if i > 0 { bapp(ec, val, ", "); }
            bapp(ec, val, get_str_list(rt_buf[..], rt_offs[..], rt_lens[..], i));
        }
    } else {
        bapp(ec, val, "()");
    }
}

// `x := v` for a variable or field path: `s.items := v` is
// `s := { s with items := v }`. False for another target.
fn write_path_set(
    db:     const CompilerDb&,
    st:     const AnalysisState&,
    target: i32,
    val:    const u8[:],
    depth:  i32,
    out:    u8[>..]&,
) -> bool {
    var cur: u8[>..] = [];
    cur.append(val);
    var t = target;
    for step in db.nodes.len {
        guard t >= 0 && t < db.nodes.len else { return false; }
        let k = db.nodes[t].kind;
        if k == AstKind.Ident {
            write_indent(out, depth);
            write_lean_ident(out, text_of(db, db.nodes[t].span));
            out.append(" := ");
            out.append(cur[..]);
            out.append("\n");
            return true;
        }
        guard k == AstKind.FieldExpr else { return false; }
        let base_n = db.nodes[t].first;
        var upd: u8[>..] = [];
        upd.append("{ ");
        write_inline_expr(db, st, base_n, upd, false);
        upd.append(" with ");
        write_lean_member_ident(upd, trim_ascii_ws(text_of(db, db.nodes[t].aux_span)));
        upd.append(" := ");
        upd.append(cur[..]);
        upd.append(" }");
        cur.clear();
        cur.append(upd[..]);
        t = base_n;
    }
    return false;
}

recursive fn lower_call_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..4096]&,
) {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    if db.nodes[node_id].kind == AstKind.UfcsCallExpr && name == "pop" {
        var rv: u8[..4096] = [];
        let recv = db.nodes[node_id].first;
        lower_expr_buf(db, st, ec, recv, depth, out, rv);
        var act: u8[..4096] = [];
        bapp(ec, act, "Hiss.get (");
        bapp(ec, act, rv[..]);
        bapp(ec, act, ") ((Hiss.len (");
        bapp(ec, act, rv[..]);
        bapp(ec, act, ")) - 1)");
        finish_lowered(out, ec, depth, act[..], val);
        var popped: u8[>..] = [];
        popped.append("(← Hiss.pop ");
        popped.append(rv[..]);
        popped.append(")");
        if !write_path_set(db, st, recv, popped[..], depth, out) {
            ec_set_err(ec, "pop of an element in an expression");
        }
        return;
    }
    let copied = copy_builtin_arg(db, st, node_id);
    if copied >= 0 {
        lower_expr_buf(db, st, ec, copied, depth, out, val);
        return;
    }
    let pidx = find_plan_by_node(db, st, node_id);
    if is_io_builtin_call(db, node_id, pidx, "str") || is_io_builtin_call(db, node_id, pidx, "exit") {
        lower_io_builtin_call(db, st, ec, node_id, depth, out, val);
        return;
    }
    var call_buf: u8[..4096] = [];
    write_call_target_buf(db, st, ec, node_id, pidx, call_buf);
    var child = if is_abort_builtin_call(db, st, node_id, pidx) { -1 } else { db.nodes[node_id].first };
    var ai: i32 = 0;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        var av: u8[..4096] = [];
        lower_expr_buf(db, st, ec, child, depth, out, av);
        let view = call_arg_is_view(db, st, node_id, child, ai);
        hold_operand_buf(db, st, ec, child, db.nodes[child].next, true, view, depth, out, av);
        fit_lowered(ec, depth, out, call_arg_fit_cap(db, st, node_id, child, ai), av);
        bapp(ec, call_buf, " (");
        bapp(ec, call_buf, av[..]);
        bapp(ec, call_buf, ")");
        ai = inc_i32(ai);
        child = db.nodes[child].next;
    }
    // The defaults the call leaves out (write_default_args).
    let argc = count_call_args(db, node_id);
    let total = if pidx >= 0 && pidx < st.plans.len { count_fn_params(db, st.plans[pidx].fn_node) } else { argc };
    var di = argc;
    for step in db.nodes.len {
        guard di < total else { break; }
        let def_n = left_out_default_at(db, st, node_id, pidx, di);
        if def_n >= 0 {
            var dv: u8[..4096] = [];
            lower_expr_buf(db, st, ec, def_n, depth, out, dv);
            bapp(ec, call_buf, " (");
            bapp(ec, call_buf, dv[..]);
            bapp(ec, call_buf, ")");
        }
        di = inc_i32(di);
    }
    if pidx >= 0 && pidx < st.plans.len && st.plans[pidx].mut_ref_count > 0 {
        emit_lower_call_mut_ref(db, st, ec, node_id, pidx, call_buf[..], depth, out, val);
        return;
    }
    let is_ext = pidx >= 0 && pidx < st.plans.len
        && (db.nodes[st.plans[pidx].fn_node].flags & FN_FLAG_EXTERN) != 0;
    let bname = if (pidx < 0 || is_ext) && db.nodes[node_id].kind == AstKind.CallExpr {
        lean_scalar_builtin_name(name)
    } else {
        ""
    };
    let is_mon_builtin = name == "assert" || bname == "Hiss.div_euclid" || bname == "Hiss.rem" || bname == "Hiss.abort";
    let monadic = is_mon_builtin || (pidx >= 0 && pidx < st.plans.len && st.plans[pidx].may_abort);
    if monadic {
        finish_lowered(out, ec, depth, call_buf[..], val);
        return;
    }
    val.clear();
    bapp(ec, val, "(");
    bapp(ec, val, call_buf[..]);
    bapp(ec, val, if is_first_of_pair(db, node_id, bname) { ").1" } else { ")" });
}

recursive fn emit_lower_match_body(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    body_id: i32,
    is_bool: bool,
    depth:   i32,
    out:     u8[>..]&,
) {
    let body = unwrap_single_block_expr(db, body_id);
    if body >= 0 && body < db.nodes.len && db.nodes[body].kind == AstKind.Block {
        ec_set_err(ec, "multi-statement block in lowered match expression");
    }
    var av: u8[..4096] = [];
    lower_expr_buf(db, st, ec, body, depth, out, av);
    write_indent(out, depth);
    out.append(if is_bool { "pure ((" } else { "pure (" });
    out.append(av[..]);
    out.append(if is_bool { ") : Bool)\n" } else { ")\n" });
}

recursive fn lower_match_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..4096]&,
) {
    let scrut = db.nodes[node_id].first;
    guard scrut >= 0 && scrut < db.nodes.len else { val.clear(); bapp(ec, val, "0"); return; }
    let scrut_sym = if db.nodes[scrut].ty_kind == TyKind.Enum { db.nodes[scrut].ty_sym } else { -1 };
    let is_bool = db.nodes[node_id].ty_kind == TyKind.Bool;
    var sv: u8[..4096] = [];
    lower_expr_buf(db, st, ec, scrut, depth, out, sv);
    var stmp: u8[..64] = [];
    write_tmp_name(ec, stmp);
    write_indent(out, depth);
    out.append("let ");
    out.append(stmp[..]);
    out.append(" := ");
    out.append(sv[..]);
    out.append("\n");
    var arm_count: i32 = 0;
    var ac = db.nodes[scrut].next;
    for step in db.nodes.len {
        guard ac >= 0 && ac < db.nodes.len else { break; }
        arm_count = inc_i32(arm_count);
        ac = db.nodes[ac].next;
    }
    var rtmp: u8[..64] = [];
    write_tmp_name(ec, rtmp);
    write_indent(out, depth);
    out.append("let ");
    out.append(rtmp[..]);
    out.append(" ← ");
    var arm = db.nodes[scrut].next;
    var emitted_else = false;
    for idx in arm_count {
        guard arm >= 0 && arm < db.nodes.len else { break; }
        if idx > 0 {
            write_indent(out, depth);
            out.append("else ");
        }
        if is_pat_node_wild(db, arm) || inc_i32(idx) == arm_count {
            out.append("do\n");
            emit_lower_match_body(db, st, ec, db.nodes[arm].first, is_bool, add_i32(depth, 1), out);
            emitted_else = true;
            break;
        }
        out.append("if ");
        {
            var tmp_c: u8[>..] = [];
            write_arm_pat_cond(db, st, scrut_sym, stmp[..], arm, tmp_c, db.nodes[scrut].ty_kind);
            out.append(tmp_c[..]);
        }
        out.append(" then do\n");
        emit_lower_match_body(db, st, ec, db.nodes[arm].first, is_bool, add_i32(depth, 1), out);
        arm = db.nodes[arm].next;
    }
    if !emitted_else {
        write_indent(out, depth);
        out.append("else pure default\n");
    }
    val.clear();
    bapp(ec, val, rtmp[..]);
}

recursive fn lower_slice_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    raw:     u8[..4096]&,
) {
    let flags = db.nodes[node_id].flags;
    let base, lo_n, hi_n = slice_bound_nodes(db, node_id);
    var bv: u8[..4096] = [];
    lower_expr_buf(db, st, ec, base, depth, out, bv);
    if base >= 0 {
        hold_operand_buf(db, st, ec, base, db.nodes[base].next, true, place_root(db, base) >= 0, depth, out, bv);
    }
    var lv: u8[..4096] = [];
    if lo_n >= 0 {
        var lo_raw: u8[..4096] = [];
        lower_expr_buf(db, st, ec, lo_n, depth, out, lo_raw);
        hold_operand_buf(db, st, ec, lo_n, hi_n, false, false, depth, out, lo_raw);
        if (flags & SLICE_FLAG_NEG_LO) != 0 {
            bapp(ec, lv, "(Hiss.len (");
            bapp(ec, lv, bv[..]);
            bapp(ec, lv, ")) - (");
            bapp(ec, lv, lo_raw[..]);
            bapp(ec, lv, ")");
        } else {
            bapp(ec, lv, lo_raw[..]);
        }
    } else {
        bapp(ec, lv, "0");
    }
    var hv: u8[..4096] = [];
    if hi_n >= 0 {
        var hi_raw: u8[..4096] = [];
        lower_expr_buf(db, st, ec, hi_n, depth, out, hi_raw);
        if (flags & SLICE_FLAG_NEG_HI) != 0 {
            bapp(ec, hv, "(Hiss.len (");
            bapp(ec, hv, bv[..]);
            bapp(ec, hv, ")) - (");
            bapp(ec, hv, hi_raw[..]);
            bapp(ec, hv, ")");
        } else {
            bapp(ec, hv, hi_raw[..]);
        }
    } else {
        bapp(ec, hv, "Hiss.len (");
        bapp(ec, hv, bv[..]);
        bapp(ec, hv, ")");
    }
    var act: u8[..4096] = [];
    bapp(ec, act, "Hiss.slice (");
    bapp(ec, act, bv[..]);
    bapp(ec, act, ") (");
    bapp(ec, act, lv[..]);
    bapp(ec, act, ") (");
    bapp(ec, act, hv[..]);
    bapp(ec, act, ")");
    finish_lowered(out, ec, depth, act[..], raw);
}

recursive fn lower_index_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    raw:     u8[..4096]&,
) {
    let base = db.nodes[node_id].first;
    let idx = if base >= 0 { db.nodes[base].next } else { -1 };
    var bv: u8[..4096] = [];
    var iv: u8[..4096] = [];
    lower_expr_buf(db, st, ec, base, depth, out, bv);
    // The array a variable, field or element holds is read where it is
    // indexed (goose_spec.md §2); another value now.
    hold_operand_buf(db, st, ec, base, idx, false, place_root(db, base) >= 0, depth, out, bv);
    lower_expr_buf(db, st, ec, idx, depth, out, iv);
    var act: u8[..4096] = [];
    bapp(ec, act, "Hiss.get (");
    bapp(ec, act, bv[..]);
    bapp(ec, act, ") (");
    bapp(ec, act, iv[..]);
    bapp(ec, act, ")");
    finish_lowered(out, ec, depth, act[..], raw);
}

recursive fn lower_unary_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    raw:     u8[..4096]&,
) {
    let op = db.nodes[node_id].op_tok;
    let sub = db.nodes[node_id].first;
    let sub_k = if sub >= 0 { db.nodes[sub].kind } else { AstKind.Ident };
    var sv: u8[..4096] = [];
    lower_expr_buf(db, st, ec, sub, depth, out, sv);
    if op == TOK_MINUS && st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) && sub_k != AstKind.IntLit {
        var act: u8[..4096] = [];
        bapp(ec, act, "Hiss.negChecked (");
        bapp(ec, act, sv[..]);
        bapp(ec, act, ")");
        finish_lowered(out, ec, depth, act[..], raw);
        return;
    }
    if op == TOK_AMP {
        bapp(ec, raw, sv[..]);
        return;
    }
    bapp(ec, raw, if op == TOK_MINUS { "(-(" } else if op == TOK_BANG { "(!(" } else { "(~~~(" });
    bapp(ec, raw, sv[..]);
    if op == TOK_TILDE && (sub_k == AstKind.IntLit || sub_k == AstKind.CharLit) {
        let tk = db.nodes[node_id].ty_kind;
        bapp(ec, raw, " : ");
        bapp(ec, raw, if is_int_ty(tk) { lean_ty_kind_name(tk) } else { "Int64" });
    }
    bapp(ec, raw, "))");
}

recursive fn lower_cast_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    raw:     u8[..4096]&,
) {
    let lhs = db.nodes[node_id].first;
    let tname = cast_target_name(db, node_id);
    var lv: u8[..4096] = [];
    lower_expr_buf(db, st, ec, lhs, depth, out, lv);
    // An untyped literal expression is an i64 in Goose.
    let src_ty = if db.nodes[lhs].ty_kind == TyKind.IntLit { TyKind.I64 } else { db.nodes[lhs].ty_kind };
    if cast_operand_ascribed(db, lhs, src_ty) {
        bapp(ec, lv, " : ");
        bapp(ec, lv, lean_ty_kind_name(src_ty));
    }
    let dst = db.nodes[node_id].ty_kind;
    let checked = st.debug_mode && db.nodes[node_id].cast_mode == CastMode.CheckedAs && !is_float_ty(dst);
    let conv = conv_fn_name(src_ty, dst, checked);
    if checked {
        var act: u8[..4096] = [];
        bapp(ec, act, "(");
        bapp(ec, act, conv);
        bapp(ec, act, " (");
        bapp(ec, act, lv[..]);
        bapp(ec, act, ") : Res ");
        bapp(ec, act, tname);
        bapp(ec, act, ")");
        finish_lowered(out, ec, depth, act[..], raw);
        return;
    }
    bapp(ec, raw, "(");
    bapp(ec, raw, conv);
    bapp(ec, raw, " (");
    bapp(ec, raw, lv[..]);
    bapp(ec, raw, ") : ");
    bapp(ec, raw, tname);
    bapp(ec, raw, ")");
}

// A struct or variant literal with a field value to lower (an aborting
// operand of an `if`, say): the values in order (goose_spec.md §4.2), then
// the literal, written by write_struct_lit_vals as an inline one is. The
// values are held in bounded buffers: nothing growable may be live across
// the lowering's recursion.
recursive fn lower_struct_lit(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    raw:     u8[..4096]&,
) {
    var vbuf:  u8[..8192] = [];
    var voffs: i32[..256] = [];
    var vlens: i32[..256] = [];
    var cur = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.FieldDecl {
            var fv: u8[..4096] = [];
            lower_expr_buf(db, st, ec, db.nodes[cur].first, depth, out, fv);
            let view = dest_is_view(lit_field_desc(db, node_id, cur));
            hold_operand_buf(db, st, ec, db.nodes[cur].first, db.nodes[cur].next, true, view, depth, out, fv);
            fit_lowered(ec, depth, out, lit_field_fit_cap(db, node_id, cur), fv);
            if voffs.len < voffs.cap {
                voffs.push(vbuf.len as i32);
                vlens.push(fv.len as i32);
            } else {
                ec.buf_overflow = true;
            }
            bapp(ec, vbuf, fv[..]);
        }
        cur = db.nodes[cur].next;
    }
    var lit: u8[>..] = [];
    write_struct_lit_vals(db, st, node_id, vbuf[..], voffs[..], vlens[..], lit);
    bapp(ec, raw, lit[..]);
}

// An array literal with an element to lower: the elements in order (`[v;
// n]` evaluates v once), then the literal, typed as write_array_lit_inline
// types it.
recursive fn lower_array_lit(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    raw:     u8[..4096]&,
) {
    let ascribe = array_lit_needs_ascription(db, node_id);
    if ascribe { bapp(ec, raw, "("); }
    var cur = db.nodes[node_id].first;
    if (db.nodes[node_id].flags & ARRAY_LIT_FLAG_REPEAT) != 0 {
        var vv: u8[..4096] = [];
        lower_expr_buf(db, st, ec, cur, depth, out, vv);
        var head: u8[>..] = [];
        write_replicate_head(db, st, db.nodes[cur].next, head);
        bapp(ec, raw, head[..]);
        bapp(ec, raw, " (");
        bapp(ec, raw, vv[..]);
        bapp(ec, raw, "))");
    } else {
        bapp(ec, raw, "#[");
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            var ev: u8[..4096] = [];
            lower_expr_buf(db, st, ec, cur, depth, out, ev);
            hold_operand_buf(db, st, ec, cur, db.nodes[cur].next, true, false, depth, out, ev);
            if cur != db.nodes[node_id].first { bapp(ec, raw, ", "); }
            bapp(ec, raw, ev[..]);
            cur = db.nodes[cur].next;
        }
        bapp(ec, raw, "]");
    }
    if ascribe {
        bapp(ec, raw, " : Array ");
        bapp(ec, raw, lean_ty_kind_name(db.nodes[node_id].elem_ty));
        bapp(ec, raw, ")");
    }
}

// A field of a value to lower; an enum variant (`E.v`) has nothing to.
recursive fn lower_field_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    raw:     u8[..4096]&,
) {
    let base = db.nodes[node_id].first;
    let fname = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
    var bv: u8[..4096] = [];
    lower_expr_buf(db, st, ec, base, depth, out, bv);
    if base >= 0 && is_slice_or_buf_ty(db.nodes[base].ty_kind) && fname == "len" {
        bapp(ec, raw, "(Hiss.len (");
        bapp(ec, raw, bv[..]);
        bapp(ec, raw, "))");
        return;
    }
    var name: u8[>..] = [];
    write_lean_member_ident(name, fname);
    bapp(ec, raw, "(");
    bapp(ec, raw, bv[..]);
    bapp(ec, raw, ").");
    bapp(ec, raw, name[..]);
}

// What lower_expr_buf lowers by its parts: every node with operands, so a
// nested action never stays inside a branch of an expression (an `if` in a
// struct literal's field, say).
recursive fn lower_composite_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    raw:     u8[..4096]&,
) -> bool {
    let k = db.nodes[node_id].kind;
    if k == AstKind.StructLit && db.nodes[node_id].first >= 0 {
        lower_struct_lit(db, st, ec, node_id, depth, out, raw);
        return true;
    }
    if k == AstKind.ArrayLit && db.nodes[node_id].first >= 0 {
        lower_array_lit(db, st, ec, node_id, depth, out, raw);
        return true;
    }
    if k == AstKind.FieldExpr && db.nodes[node_id].first >= 0 && db.nodes[db.nodes[node_id].first].ty_kind != TyKind.Enum {
        lower_field_expr(db, st, ec, node_id, depth, out, raw);
        return true;
    }
    if k == AstKind.BlockExpr {
        let inner = unwrap_single_block_expr(db, db.nodes[node_id].first);
        if inner >= 0 {
            lower_expr_buf(db, st, ec, inner, depth, out, raw);
            return true;
        }
    }
    return false;
}

recursive fn lower_expr_buf(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..4096]&,
) {
    guard node_id >= 0 && node_id < db.nodes.len else { val.clear(); bapp(ec, val, "0"); return; }
    if !node_may_abort(db, st, node_id) && !subtree_has_mut_ref(db, st, node_id) {
        var tmp: u8[>..] = [];
        write_inline_expr(db, st, node_id, tmp, false);
        val.clear();
        bapp(ec, val, tmp[..]);
        return;
    }
    let k = db.nodes[node_id].kind;
    var raw: u8[..4096] = [];
    if k == AstKind.BinaryExpr { lower_bin_expr(db, st, ec, node_id, depth, out, raw); }
    else if k == AstKind.IfExpr { lower_if_expr(db, st, ec, node_id, depth, out, raw); }
    else if k == AstKind.MatchStmt { lower_match_expr(db, st, ec, node_id, depth, out, raw); }
    else if k == AstKind.SliceExpr { lower_slice_expr(db, st, ec, node_id, depth, out, raw); }
    else if k == AstKind.IndexExpr { lower_index_expr(db, st, ec, node_id, depth, out, raw); }
    else if k == AstKind.UnaryExpr { lower_unary_expr(db, st, ec, node_id, depth, out, raw); }
    else if k == AstKind.CastExpr { lower_cast_expr(db, st, ec, node_id, depth, out, raw); }
    else if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        lower_call_expr(db, st, ec, node_id, depth, out, raw);
    } else if !lower_composite_expr(db, st, ec, node_id, depth, out, raw) {
        var tmp: u8[>..] = [];
        write_inline_raw(db, st, node_id, tmp, false);
        bapp(ec, raw, tmp[..]);
    }
    val.clear();
    let cty = db.nodes[node_id].coerce_ty;
    let src = db.nodes[node_id].ty_kind;
    if (cty != TyKind.Unknown && is_int_ty(cty)) || (is_float_ty(cty) && cty != src) {
        bapp(ec, val, "(");
        bapp(ec, val, if is_int_ty(cty) { "Hiss.cast" } else { conv_fn_name(src, cty, false) });
        bapp(ec, val, " ");
        bapp(ec, val, raw[..]);
        bapp(ec, val, " : ");
        bapp(ec, val, lean_ty_kind_name(cty));
        bapp(ec, val, ")");
        return;
    }
    bapp(ec, val, raw[..]);
}

fn lower_expr_to_val(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[>..]&,
) {
    var buf: u8[..4096] = [];
    lower_expr_buf(db, st, ec, node_id, depth, out, buf);
    val.clear();
    val.append(buf[..]);
}
