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
    tmp_counter:   i32            = 0,
    ret_is_void:   bool           = false,
    ret_count:     i32            = 0,
    mut_ref_count: i32            = 0,
    mut_ref_names: u8[..64][..16] = [],
    in_abort_fn:   bool           = false,
    defer_nodes:   i32[..8]       = [],
    in_defer:      bool           = false,
    buf_overflow:  bool           = false,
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

fn write_one_match_pat(
    db:        const CompilerDb&,
    scrut_sym: i32,
    pat:       const u8[:],
    out:       u8[>..]&,
) {
    let p = trim_ascii_ws(pat);
    guard p.len > 0 else { out.append("0"); return; }
    if p[0] == '\'' {
        format_int(out, decode_char_literal(p));
        return;
    }
    if (p[0] >= '0' && p[0] <= '9') || p[0] == '-' {
        write_lean_int_lit(out, p);
        return;
    }
    if scrut_sym >= 0 && scrut_sym < db.symbols.len && db.symbols[scrut_sym].kind == SymKind.EnumSym {
        if slice_find(p, ".") < 0 && slice_find(p, "::") < 0 && enum_has_variant(db, scrut_sym, p) {
            write_lean_ident(out, text_of(db, db.symbols[scrut_sym].name_span));
            out.append(".");
            write_lean_ident(out, p);
            return;
        }
    }
    write_lean_ident(out, p);
}

fn write_match_pat_cond(
    db:         const CompilerDb&,
    scrut_sym:  i32,
    scrut_expr: const u8[:],
    pat_raw:    const u8[:],
    out:        u8[>..]&,
) {
    var rest = trim_ascii_ws(pat_raw);
    var first = true;
    for step in inc_i64(rest.len) {
        let part, tail, has_comma = split_match_pat(rest);
        let p = trim_ascii_ws(part);
        if p.len > 0 {
            if !first { out.append(" || "); }
            out.append("(");
            out.append(scrut_expr);
            out.append(" == ");
            write_one_match_pat(db, scrut_sym, p, out);
            out.append(")");
            first = false;
        }
        if !has_comma { break; }
        rest = tail;
    }
    if first { out.append("true"); }
}

fn write_coerced_wrap(out: u8[>..]&, coerce_ty: TyKind, inner: const u8[:]) {
    if coerce_ty != TyKind.Unknown && is_int_ty(coerce_ty) {
        out.append("(Hiss.cast ");
        out.append(inner);
        out.append(" : ");
        out.append(lean_ty_kind_name(coerce_ty));
        out.append(")");
        return;
    }
    out.append(inner);
}

fn write_expr_atom(db: const CompilerDb&, node_id: i32, out: u8[>..]&) {
    let k = db.nodes[node_id].kind;
    let sp = db.nodes[node_id].span;
    if k == AstKind.IntLit {
        write_lean_int_lit(out, text_of(db, sp));
        return;
    }
    if k == AstKind.CharLit {
        format_int(out, decode_char_literal(text_of(db, sp)));
        return;
    }
    if k == AstKind.BoolLit {
        out.append(if db.nodes[node_id].const_val != 0 { "true" } else { "false" });
        return;
    }
    let raw = trim_ascii_ws(text_of(db, sp));
    if k == AstKind.ArrayLit {
        if raw.len == 0 {
            out.append(if db.nodes[node_id].ty_kind == TyKind.ByteBuf { "(#[] : Array UInt8)" } else { "#[]" });
            return;
        }
        write_lean_array_lit(raw, out);
        return;
    }
    if raw.len >= 2 && raw[0] == '"' {
        write_lean_byte_array_lit(out, raw);
        return;
    }
    if slice_starts_with(raw, "default<") && slice_ends_with(raw, ">()") {
        write_lean_default_expr(raw, out);
        return;
    }
    if raw == "[]" && db.nodes[node_id].ty_kind == TyKind.ByteBuf {
        out.append("(#[] : Array UInt8)");
        return;
    }
    write_lean_ident(out, text_of(db, sp));
}

fn write_struct_lit_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
) {
    let sname = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let first_f = db.nodes[node_id].first;
    if first_f < 0 {
        out.append("({ } : ");
        write_lean_ident(out, sname);
        out.append(")");
        return;
    }
    out.append("({ ");
    var cur = first_f;
    var first = true;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.FieldDecl {
            if !first { out.append(", "); }
            write_lean_ident(out, text_of(db, db.nodes[cur].span));
            out.append(" := ");
            write_inline_expr(db, st, db.nodes[cur].first, out, false);
            first = false;
        }
        cur = db.nodes[cur].next;
    }
    out.append(" } : ");
    write_lean_ident(out, sname);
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
        write_lean_ident(out, text_of(db, db.nodes[base].span));
        out.append(".");
        write_lean_ident(out, fname);
        return;
    }
    if base >= 0 && is_slice_or_buf_ty(db.nodes[base].ty_kind) {
        if fname == "len" {
            if paren { out.append("("); }
            out.append("Hiss.len ");
            write_inline_expr(db, st, base, out, true);
            if paren { out.append(")"); }
            return;
        }
    }
    write_inline_expr(db, st, base, out, true);
    out.append(".");
    write_lean_ident(out, fname);
}

fn write_cast_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
) {
    let lhs = db.nodes[node_id].first;
    let target_name = lean_scalar_type(text_of(db, db.nodes[node_id].aux_span));
    let lk = if lhs >= 0 { db.nodes[lhs].kind } else { AstKind.Ident };
    if lk == AstKind.IntLit || lk == AstKind.CharLit {
        out.append("(");
        write_expr_atom(db, lhs, out);
        out.append(" : ");
        out.append(target_name);
        out.append(")");
        return;
    }
    if st.debug_mode && db.nodes[node_id].cast_mode == CastMode.CheckedAs {
        out.append("(← (Hiss.castChecked ");
        write_inline_expr(db, st, lhs, out, true);
        out.append(" : Res ");
        out.append(target_name);
        out.append("))");
        return;
    }
    out.append("(Hiss.cast ");
    write_inline_expr(db, st, lhs, out, true);
    out.append(" : ");
    out.append(target_name);
    out.append(")");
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
    if op == TOK_DIV || op == TOK_MOD {
        out.append("(← ");
        out.append(if op == TOK_DIV { "Hiss.div " } else { "Hiss.emod " });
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
    write_inline_expr(db, st, lhs, out, true);
    write_lean_bin_op(out, op);
    write_inline_expr(db, st, rhs, out, true);
    if paren { out.append(")"); }
}

fn write_plan_ident(db: const CompilerDb&, st: const AnalysisState&, pidx: i32, out: u8[>..]&) {
    let fn_node = st.plans[pidx].fn_node;
    let name = trim_ascii_ws(text_of(db, db.nodes[fn_node].span));
    if !st.plans[pidx].mangle_arity {
        write_lean_ident(out, name);
        return;
    }
    let clean = strip_ns_prefix(name);
    var buf: u8[..128] = [];
    copy_bounded_str(buf, clean);
    if buf.len < buf.cap { buf.push('_'); }
    let arity = count_fn_params(db, fn_node);
    var abuf: u8[..16] = [];
    if arity == 0 {
        abuf.push('0');
    } else {
        var n = arity;
        var rev: u8[..16] = [];
        for step in 12 {
            guard n > 0 else { break; }
            rev.push('0' + ((n % 10) as u8));
            n = n / 10;
        }
        for step in rev.len {
            abuf.push(rev[sub_i64(dec_i64(rev.len), step)]);
        }
    }
    for b in abuf[..] {
        if buf.len < buf.cap { buf.push(b); }
    }
    out.append(buf[..]);
}

fn write_call_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
    paren:   bool,
) {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let is_assert = name == "assert" && db.nodes[node_id].kind == AstKind.CallExpr;
    let pidx = find_plan_by_node(db, st, node_id);
    let is_ext = pidx >= 0 && pidx < st.plans.len
        && (db.nodes[st.plans[pidx].fn_node].flags & FN_FLAG_EXTERN) != 0;
    let bname = if db.nodes[node_id].kind == AstKind.CallExpr && (pidx < 0 || is_ext) {
        lean_scalar_builtin_name(name)
    } else {
        ""
    };
    let monadic = !is_assert && bname.len == 0 && is_abort_callee_node(db, st, node_id);
    if monadic { out.append("(← "); } else if paren { out.append("("); }
    if is_assert {
        out.append("Hiss.assert");
    } else if bname.len > 0 {
        out.append(bname);
    } else if pidx >= 0 && pidx < st.plans.len {
        write_plan_ident(db, st, pidx, out);
    } else {
        write_lean_ident(out, name);
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        out.append(" ");
        write_inline_expr(db, st, child, out, true);
        child = db.nodes[child].next;
    }
    if monadic || paren { out.append(")"); }
}

fn write_slice_inline(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
) {
    let flags = db.nodes[node_id].flags;
    let base = db.nodes[node_id].first;
    let c1 = if base >= 0 { db.nodes[base].next } else { -1 };
    let lo_n = if (flags & SLICE_FLAG_HAS_LO) != 0 { c1 } else { -1 };
    let hi_n = if (flags & SLICE_FLAG_HAS_HI) != 0 {
        if (flags & SLICE_FLAG_HAS_LO) != 0 { if c1 >= 0 { db.nodes[c1].next } else { -1 } } else { c1 }
    } else {
        -1
    };
    out.append("(← Hiss.slice ");
    write_inline_expr(db, st, base, out, true);
    out.append(" ");
    if lo_n >= 0 {
        write_inline_expr(db, st, lo_n, out, true);
    } else {
        out.append("0");
    }
    out.append(" ");
    if hi_n >= 0 {
        write_inline_expr(db, st, hi_n, out, true);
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
                if vname != "_" && !enum_has_variant(db, scrut_sym, vname) {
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
    scrut_sym: i32,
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
            write_one_match_pat(db, scrut_sym, p, out);
            first = false;
        }
        if !has_comma { break; }
        rest = tail;
    }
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
    let pure_enum = is_pure_enum_match(db, node_id, scrut_sym);
    if pure_enum || (arm_count > 16 && is_pure_literal_match(db, node_id, false)) {
        out.append("(match ");
        write_inline_expr(db, st, scrut, out, true);
        out.append(" with");
        var arm = db.nodes[scrut].next;
        for idx in arm_count {
            guard arm >= 0 && arm < db.nodes.len else { break; }
            let pat_raw = text_of(db, db.nodes[arm].span);
            let body = db.nodes[arm].first;
            let stop_wild = !pure_enum && (is_pat_wildcard(pat_raw) || inc_i32(idx) == arm_count);
            out.append("\n  | ");
            if stop_wild {
                out.append("_");
            } else {
                write_lean_match_pat_list(db, scrut_sym, pat_raw, out);
            }
            out.append(" => ");
            write_inline_expr(db, st, body, out, false);
            if stop_wild { break; }
            arm = db.nodes[arm].next;
        }
        out.append(")");
        return;
    }
    let simple = db.nodes[scrut].kind == AstKind.Ident;
    var sbuf: u8[..256] = [];
    if simple {
        copy_bounded_str(sbuf, strip_ns_prefix(text_of(db, db.nodes[scrut].span)));
        if is_lean_keyword(sbuf[..]) {
            var kw: u8[..256] = [];
            copy_bounded_str(kw, "«");
            for b in sbuf[..] {
                if kw.len < kw.cap { kw.push(b); }
            }
            for b in "»" {
                if kw.len < kw.cap { kw.push(b); }
            }
            copy_bounded_str(sbuf, kw[..]);
        }
    } else {
        copy_bounded_str(sbuf, "_m");
    }
    if arm_count > 16 {
        out.append("(Id.run do\n");
        if !simple {
            out.append("  let _m := ");
            write_inline_expr(db, st, scrut, out, false);
            out.append("\n");
        }
        var arm = db.nodes[scrut].next;
        var emitted_ret = false;
        for idx in arm_count {
            guard arm >= 0 && arm < db.nodes.len else { break; }
            let pat_raw = text_of(db, db.nodes[arm].span);
            let body = db.nodes[arm].first;
            if is_pat_wildcard(pat_raw) || inc_i32(idx) == arm_count {
                out.append("  return ");
                write_inline_expr(db, st, body, out, false);
                out.append("\n");
                emitted_ret = true;
                break;
            }
            out.append("  if ");
            write_match_pat_cond(db, scrut_sym, sbuf[..], pat_raw, out);
            out.append(" then return ");
            write_inline_expr(db, st, body, out, false);
            out.append("\n");
            arm = db.nodes[arm].next;
        }
        if !emitted_ret { out.append("  return default\n"); }
        out.append(")");
        return;
    }
    out.append("(");
    if !simple {
        out.append("let _m := ");
        write_inline_expr(db, st, scrut, out, false);
        out.append("; ");
    }
    var arm = db.nodes[scrut].next;
    var emitted_else = false;
    for idx in arm_count {
        guard arm >= 0 && arm < db.nodes.len else { break; }
        let pat_raw = text_of(db, db.nodes[arm].span);
        let body = db.nodes[arm].first;
        if is_pat_wildcard(pat_raw) || inc_i32(idx) == arm_count {
            write_inline_expr(db, st, body, out, false);
            emitted_else = true;
            break;
        }
        out.append("if ");
        write_match_pat_cond(db, scrut_sym, sbuf[..], pat_raw, out);
        out.append(" then ");
        write_inline_expr(db, st, body, out, false);
        out.append(" else ");
        arm = db.nodes[arm].next;
    }
    if !emitted_else { out.append("default"); }
    out.append(")");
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
    if k == AstKind.UnaryExpr {
        let op = db.nodes[node_id].op_tok;
        let sub = db.nodes[node_id].first;
        let sub_k = if sub >= 0 { db.nodes[sub].kind } else { AstKind.Ident };
        if op == TOK_MINUS && st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) && sub_k != AstKind.IntLit {
            out.append("(← Hiss.negChecked ");
            write_inline_expr(db, st, sub, out, true);
            out.append(")");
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
        return;
    }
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
        if (db.nodes[node_id].flags & ARRAY_LIT_FLAG_REPEAT) != 0 {
            let val_n = db.nodes[node_id].first;
            let cnt_n = db.nodes[val_n].next;
            out.append("(Array.replicate ");
            if cnt_n >= 0 && db.nodes[cnt_n].kind == AstKind.IntLit {
                write_expr_atom(db, cnt_n, out);
            } else {
                out.append("(");
                write_inline_expr(db, st, cnt_n, out, false);
                out.append(").toNatClampNeg");
            }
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
        return;
    }
    if k == AstKind.IfExpr {
        let cond_n = db.nodes[node_id].first;
        let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
        out.append("(if ");
        write_inline_expr(db, st, cond_n, out, false);
        out.append(" then ");
        write_inline_expr(db, st, then_n, out, false);
        out.append(" else ");
        write_inline_expr(db, st, else_n, out, false);
        out.append(")");
        return;
    }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        write_call_inline(db, st, node_id, out, paren);
        return;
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
    write_inline_raw(db, st, node_id, out, paren);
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

fn bapp_lean_ident<B>(ec: EmitCtx&, dst: B&, name: const u8[:]) {
    let t = strip_ns_prefix(name);
    if is_lean_keyword(t) {
        bapp(ec, dst, "«");
        bapp(ec, dst, t);
        bapp(ec, dst, "»");
        return;
    }
    bapp(ec, dst, t);
}

fn finish_lowered(
    out:    u8[>..]&,
    ec:     EmitCtx&,
    depth:  i32,
    action: const u8[:],
    val:    u8[..2048]&,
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
    val:     u8[..2048]&,
) {
    let op = db.nodes[node_id].op_tok;
    let lhs = db.nodes[node_id].first;
    let rhs = if lhs >= 0 { db.nodes[lhs].next } else { -1 };
    var lv: u8[..2048] = [];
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
        var rv: u8[..2048] = [];
        lower_expr_buf(db, st, ec, rhs, add_i32(depth, 1), out, rv);
        write_indent(out, add_i32(depth, 1));
        out.append("pure (");
        out.append(rv[..]);
        out.append(" : Bool)\n");
        write_indent(out, depth);
        out.append("else pure false\n");
    } else {
        out.append(" then pure true else do\n");
        var rv: u8[..2048] = [];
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
    val:     u8[..2048]&,
) {
    let cond_n = db.nodes[node_id].first;
    let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
    var cv: u8[..2048] = [];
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
    var tv: u8[..2048] = [];
    lower_expr_buf(db, st, ec, then_n, add_i32(depth, 1), out, tv);
    write_indent(out, add_i32(depth, 1));
    out.append(if is_bool { "pure ((" } else { "pure (" });
    out.append(tv[..]);
    out.append(if is_bool { ") : Bool)\n" } else { ")\n" });
    write_indent(out, depth);
    out.append("else do\n");
    var ev: u8[..2048] = [];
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
    val:     u8[..2048]&,
) {
    let op = db.nodes[node_id].op_tok;
    if op == TOK_ANDAND || op == TOK_OROR {
        lower_short_circuit(db, st, ec, node_id, depth, out, val);
        return;
    }
    let lhs = db.nodes[node_id].first;
    let rhs = if lhs >= 0 { db.nodes[lhs].next } else { -1 };
    var lv: u8[..2048] = [];
    var rv: u8[..2048] = [];
    lower_expr_buf(db, st, ec, lhs, depth, out, lv);
    lower_expr_buf(db, st, ec, rhs, depth, out, rv);
    let dbg_fn = if st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
        debug_bin_helper(op)
    } else {
        ""
    };
    var act: u8[..2048] = [];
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
    let is_rel = op == TOK_LT || op == TOK_LE || op == TOK_GT || op == TOK_GE;
    bapp(ec, val, if is_rel { "(decide ((" } else { "((" });
    bapp(ec, val, lv[..]);
    bapp(ec, val, ")");
    var opb: u8[..16] = [];
    {
        var tmp_op: u8[>..] = [];
        write_lean_bin_op(tmp_op, op);
        bapp(ec, opb, tmp_op[..]);
    }
    bapp(ec, val, opb[..]);
    bapp(ec, val, "(");
    bapp(ec, val, rv[..]);
    bapp(ec, val, if is_rel { ")))" } else { "))" });
}

fn collect_mut_ref_bindings(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    rhs:     i32,
    pidx:    i32,
    mr_tmps: u8[..64][..16]&,
    mr_tgts: u8[..64][..16]&,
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
                mr_tmps.push(tb);
                var gb: u8[..64] = [];
                copy_bounded_str(gb, trim_ascii_ws(text_of(db, db.nodes[anode].span)));
                mr_tgts.push(gb);
            }
            pnode = db.nodes[pnode].next;
            anode = db.nodes[anode].next;
        } else {
            break;
        }
    }
}

recursive fn lower_call_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..2048]&,
) {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let pidx = find_plan_by_node(db, st, node_id);
    let is_ext = pidx >= 0 && pidx < st.plans.len
        && (db.nodes[st.plans[pidx].fn_node].flags & FN_FLAG_EXTERN) != 0;
    let bname = if (pidx < 0 || is_ext) && db.nodes[node_id].kind == AstKind.CallExpr {
        lean_scalar_builtin_name(name)
    } else {
        ""
    };
    var call_buf: u8[..2048] = [];
    if bname.len > 0 {
        bapp(ec, call_buf, bname);
    } else if pidx >= 0 && pidx < st.plans.len && st.plans[pidx].mangle_arity {
        var nb: u8[>..] = [];
        write_plan_ident(db, st, pidx, nb);
        bapp(ec, call_buf, nb[..]);
    } else {
        bapp_lean_ident(ec, call_buf, name);
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        var av: u8[..2048] = [];
        lower_expr_buf(db, st, ec, child, depth, out, av);
        bapp(ec, call_buf, " (");
        bapp(ec, call_buf, av[..]);
        bapp(ec, call_buf, ")");
        child = db.nodes[child].next;
    }
    if pidx >= 0 && pidx < st.plans.len && st.plans[pidx].mut_ref_count > 0 {
        let callee = st.plans[pidx];
        var mr_tmps: u8[..64][..16] = [];
        var mr_tgts: u8[..64][..16] = [];
        collect_mut_ref_bindings(db, st, ec, node_id, pidx, mr_tmps, mr_tgts);
        var ret_tmps: u8[..64][..16] = [];
        if !callee.ret_is_void {
            for ri in callee.ret_count {
                var rt: u8[..64] = [];
                write_tmp_name(ec, rt);
                ret_tmps.push(rt);
            }
        }
        let total_outs = add_i32(callee.ret_count, mr_tmps.len as i32);
        write_indent(out, depth);
        out.append("let ");
        if total_outs > 1 { out.append("("); }
        var first = true;
        for i in ret_tmps.len {
            if !first { out.append(", "); }
            out.append(ret_tmps[i][..]);
            first = false;
        }
        for i in mr_tmps.len {
            if !first { out.append(", "); }
            out.append(mr_tmps[i][..]);
            first = false;
        }
        if total_outs > 1 { out.append(")"); }
        out.append(if callee.may_abort { " ← " } else { " := " });
        out.append(call_buf[..]);
        out.append("\n");
        for i in mr_tmps.len {
            write_indent(out, depth);
            write_lean_ident(out, mr_tgts[i][..]);
            out.append(" := ");
            out.append(mr_tmps[i][..]);
            out.append("\n");
        }
        val.clear();
        if ret_tmps.len > 0 {
            for i in ret_tmps.len {
                if i > 0 { bapp(ec, val, ", "); }
                bapp(ec, val, ret_tmps[i][..]);
            }
        } else {
            bapp(ec, val, "()");
        }
        return;
    }
    let monadic = pidx >= 0 && pidx < st.plans.len && st.plans[pidx].may_abort;
    if monadic {
        finish_lowered(out, ec, depth, call_buf[..], val);
        return;
    }
    val.clear();
    bapp(ec, val, "(");
    bapp(ec, val, call_buf[..]);
    bapp(ec, val, ")");
}

recursive fn lower_match_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..2048]&,
) {
    let scrut = db.nodes[node_id].first;
    guard scrut >= 0 && scrut < db.nodes.len else { val.clear(); bapp(ec, val, "0"); return; }
    let scrut_sym = if db.nodes[scrut].ty_kind == TyKind.Enum { db.nodes[scrut].ty_sym } else { -1 };
    let is_bool = db.nodes[node_id].ty_kind == TyKind.Bool;
    var sv: u8[..2048] = [];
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
        let pat_raw = text_of(db, db.nodes[arm].span);
        let body = db.nodes[arm].first;
        if idx > 0 {
            write_indent(out, depth);
            out.append("else ");
        }
        if is_pat_wildcard(pat_raw) || inc_i32(idx) == arm_count {
            if idx == 0 { out.append("do\n"); } else { out.append("do\n"); }
            var av: u8[..2048] = [];
            lower_expr_buf(db, st, ec, body, add_i32(depth, 1), out, av);
            write_indent(out, add_i32(depth, 1));
            out.append(if is_bool { "pure ((" } else { "pure (" });
            out.append(av[..]);
            out.append(if is_bool { ") : Bool)\n" } else { ")\n" });
            emitted_else = true;
            break;
        }
        out.append("if ");
        var cond_buf: u8[..2048] = [];
        {
            var tmp_c: u8[>..] = [];
            write_match_pat_cond(db, scrut_sym, stmp[..], pat_raw, tmp_c);
            bapp(ec, cond_buf, tmp_c[..]);
        }
        out.append(cond_buf[..]);
        out.append(" then do\n");
        var av: u8[..2048] = [];
        lower_expr_buf(db, st, ec, body, add_i32(depth, 1), out, av);
        write_indent(out, add_i32(depth, 1));
        out.append(if is_bool { "pure ((" } else { "pure (" });
        out.append(av[..]);
        out.append(if is_bool { ") : Bool)\n" } else { ")\n" });
        arm = db.nodes[arm].next;
    }
    if !emitted_else {
        write_indent(out, depth);
        out.append("else pure default\n");
    }
    val.clear();
    bapp(ec, val, rtmp[..]);
}

recursive fn lower_expr_buf(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[..2048]&,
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
    var raw: u8[..2048] = [];
    if k == AstKind.BinaryExpr {
        lower_bin_expr(db, st, ec, node_id, depth, out, raw);
    } else if k == AstKind.IfExpr {
        lower_if_expr(db, st, ec, node_id, depth, out, raw);
    } else if k == AstKind.MatchStmt {
        lower_match_expr(db, st, ec, node_id, depth, out, raw);
    } else if k == AstKind.SliceExpr {
        let flags = db.nodes[node_id].flags;
        let base = db.nodes[node_id].first;
        let c1 = if base >= 0 { db.nodes[base].next } else { -1 };
        let lo_n = if (flags & SLICE_FLAG_HAS_LO) != 0 { c1 } else { -1 };
        let hi_n = if (flags & SLICE_FLAG_HAS_HI) != 0 {
            if (flags & SLICE_FLAG_HAS_LO) != 0 { if c1 >= 0 { db.nodes[c1].next } else { -1 } } else { c1 }
        } else {
            -1
        };
        var bv: u8[..2048] = [];
        lower_expr_buf(db, st, ec, base, depth, out, bv);
        var lv: u8[..2048] = [];
        if lo_n >= 0 { lower_expr_buf(db, st, ec, lo_n, depth, out, lv); } else { bapp(ec, lv, "0"); }
        var hv: u8[..2048] = [];
        if hi_n >= 0 {
            lower_expr_buf(db, st, ec, hi_n, depth, out, hv);
        } else {
            bapp(ec, hv, "Hiss.len (");
            bapp(ec, hv, bv[..]);
            bapp(ec, hv, ")");
        }
        var act: u8[..2048] = [];
        bapp(ec, act, "Hiss.slice (");
        bapp(ec, act, bv[..]);
        bapp(ec, act, ") (");
        bapp(ec, act, lv[..]);
        bapp(ec, act, ") (");
        bapp(ec, act, hv[..]);
        bapp(ec, act, ")");
        finish_lowered(out, ec, depth, act[..], raw);
    } else if k == AstKind.IndexExpr {
        let base = db.nodes[node_id].first;
        let idx = if base >= 0 { db.nodes[base].next } else { -1 };
        var bv: u8[..2048] = [];
        var iv: u8[..2048] = [];
        lower_expr_buf(db, st, ec, base, depth, out, bv);
        lower_expr_buf(db, st, ec, idx, depth, out, iv);
        var act: u8[..2048] = [];
        bapp(ec, act, "Hiss.get (");
        bapp(ec, act, bv[..]);
        bapp(ec, act, ") (");
        bapp(ec, act, iv[..]);
        bapp(ec, act, ")");
        finish_lowered(out, ec, depth, act[..], raw);
    } else if k == AstKind.UnaryExpr {
        let op = db.nodes[node_id].op_tok;
        var sv: u8[..2048] = [];
        lower_expr_buf(db, st, ec, db.nodes[node_id].first, depth, out, sv);
        if op == TOK_MINUS && st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
            var act: u8[..2048] = [];
            bapp(ec, act, "Hiss.negChecked (");
            bapp(ec, act, sv[..]);
            bapp(ec, act, ")");
            finish_lowered(out, ec, depth, act[..], raw);
        } else {
            bapp(ec, raw, if op == TOK_MINUS { "(-(" } else if op == TOK_BANG { "(!(" } else { "(~~~(" });
            bapp(ec, raw, sv[..]);
            bapp(ec, raw, "))");
        }
    } else if k == AstKind.CastExpr {
        let lhs = db.nodes[node_id].first;
        let tname = lean_scalar_type(text_of(db, db.nodes[node_id].aux_span));
        var lv: u8[..2048] = [];
        lower_expr_buf(db, st, ec, lhs, depth, out, lv);
        if st.debug_mode && db.nodes[node_id].cast_mode == CastMode.CheckedAs {
            var act: u8[..2048] = [];
            bapp(ec, act, "(Hiss.castChecked (");
            bapp(ec, act, lv[..]);
            bapp(ec, act, ") : Res ");
            bapp(ec, act, tname);
            bapp(ec, act, ")");
            finish_lowered(out, ec, depth, act[..], raw);
        } else {
            bapp(ec, raw, "(Hiss.cast (");
            bapp(ec, raw, lv[..]);
            bapp(ec, raw, ") : ");
            bapp(ec, raw, tname);
            bapp(ec, raw, ")");
        }
    } else if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        lower_call_expr(db, st, ec, node_id, depth, out, raw);
    } else {
        var tmp: u8[>..] = [];
        write_inline_raw(db, st, node_id, tmp, false);
        bapp(ec, raw, tmp[..]);
    }
    val.clear();
    let cty = db.nodes[node_id].coerce_ty;
    if cty != TyKind.Unknown && is_int_ty(cty) {
        bapp(ec, val, "(Hiss.cast ");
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
    var buf: u8[..2048] = [];
    lower_expr_buf(db, st, ec, node_id, depth, out, buf);
    val.clear();
    val.append(buf[..]);
}
