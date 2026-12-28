// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Lean 4 module emitter for structs, enums/ADTs, consts, and functions.

import std;
import model.db;
import config.loader;
import sema.types;
import sema.aborts;
import .lean_fmt;
import .lean_ctrl;

recursive fn needs_sc_lower(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.BinaryExpr {
        let op = db.nodes[node_id].op_tok;
        let lhs = db.nodes[node_id].first;
        let rhs = if lhs >= 0 { db.nodes[lhs].next } else { -1 };
        if (op == TOK_ANDAND || op == TOK_OROR) && node_may_abort(db, st, rhs) {
            return true;
        }
        return needs_sc_lower(db, st, lhs) || needs_sc_lower(db, st, rhs);
    }
    if k == AstKind.IfExpr {
        let cond_n = db.nodes[node_id].first;
        let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
        return node_may_abort(db, st, then_n)
            || node_may_abort(db, st, else_n)
            || needs_sc_lower(db, st, cond_n)
            || needs_sc_lower(db, st, then_n)
            || needs_sc_lower(db, st, else_n);
    }
    if k == AstKind.SliceExpr {
        let base, _, hi_n = slice_bound_nodes(db, node_id);
        let flags = db.nodes[node_id].flags;
        let dup_base = hi_n < 0 || (flags & (SLICE_FLAG_NEG_LO | SLICE_FLAG_NEG_HI)) != 0;
        if dup_base && base >= 0 && db.nodes[base].kind != AstKind.Ident {
            return true;
        }
    }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        if call_has_mut_ref(db, st, node_id) { return true; }
        if k == AstKind.UfcsCallExpr && trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == "pop" {
            return true;
        }
    }
    if k == AstKind.MatchStmt && (db.nodes[node_id].flags & MATCH_FLAG_EXPR) != 0 {
        if node_may_abort(db, st, node_id) || subtree_has_mut_ref(db, st, node_id) { return true; }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if needs_sc_lower(db, st, child) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

fn emit_cond_val(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    val:     u8[>..]&,
) {
    if needs_sc_lower(db, st, node_id) {
        lower_expr_to_val(db, st, ec, node_id, depth, out, val);
        return;
    }
    val.clear();
    write_inline_expr(db, st, node_id, val, false);
}

fn write_let_lhs(out: u8[>..]&, raw: const u8[:]) {
    let t = trim_ascii_ws(raw);
    if slice_find(t, ",") < 0 {
        write_lean_ident(out, t);
        return;
    }
    out.append("(");
    var rest = t;
    var first = true;
    for step in inc_i64(t.len) {
        let part, tail, has_comma = split_at_str(rest, ",");
        if !first { out.append(", "); }
        write_lean_ident(out, part);
        first = false;
        if !has_comma { break; }
        rest = tail;
    }
    out.append(")");
}

fn is_global_var_sym(db: const CompilerDb&, sym_id: i32) -> bool {
    guard sym_id >= 0 && sym_id < db.symbols.len else { return false; }
    let sym = db.symbols[sym_id];
    return sym.is_var && sym.scope_depth == 0
        && (sym.kind == SymKind.LocalSym || sym.kind == SymKind.ConstSym);
}

fn find_last_top_dot_str(s: const u8[:]) -> i64 {
    var depth: i32 = 0;
    var last:  i64 = -1;
    for i in s.len {
        let b = s[i];
        if b == '(' || b == '[' { depth = inc_i32(depth); }
        else if (b == ')' || b == ']') && depth > 0 { depth = dec_i32(depth); }
        else if b == '.' && depth == 0 { last = i; }
    }
    return last;
}

fn build_field_expr_str(base: const u8[:], field: const u8[:], val: const u8[:], out: u8[>..]&) {
    out.append("{ ");
    out.append(base);
    out.append(" with ");
    write_lean_member_ident(out, field);
    out.append(" := ");
    out.append(val);
    out.append(" }");
}

fn write_field_update(
    out:   u8[>..]&,
    base:  const u8[:],
    field: const u8[:],
    val:   const u8[:],
    depth: i32,
) {
    let dot = find_last_top_dot_str(base);
    if dot <= 0 || inc_i64(dot) >= base.len {
        write_indent(out, depth);
        write_lean_ident(out, base);
        out.append(" := { ");
        write_lean_ident(out, base);
        out.append(" with ");
        write_lean_member_ident(out, field);
        out.append(" := ");
        out.append(val);
        out.append(" }\n");
        return;
    }
    var cur_base = trim_ascii_ws(base);
    var cur_val: u8[>..] = [];
    build_field_expr_str(cur_base, field, val, cur_val);
    for step in inc_i64(base.len) {
        let d = find_last_top_dot_str(cur_base);
        if d <= 0 || inc_i64(d) >= cur_base.len { break; }
        let parent = trim_ascii_ws(cur_base[..d]);
        let fld = trim_ascii_ws(cur_base[inc_i64(d)..]);
        var next_val: u8[>..] = [];
        build_field_expr_str(parent, fld, cur_val[..], next_val);
        cur_val.clear();
        cur_val.append(next_val[..]);
        cur_base = parent;
    }
    write_indent(out, depth);
    write_lean_ident(out, cur_base);
    out.append(" := ");
    out.append(cur_val[..]);
    out.append("\n");
}

recursive fn emit_lvalue_node_set(
    db:     const CompilerDb&,
    st:     const AnalysisState&,
    ec:     EmitCtx&,
    target: i32,
    val:    const u8[:],
    depth:  i32,
    out:    u8[>..]&,
) {
    guard target >= 0 && target < db.nodes.len else {
        ec_set_err(ec, "invalid assignment target");
        return;
    }
    let tk = db.nodes[target].kind;
    if tk == AstKind.Ident {
        if is_global_var_sym(db, db.nodes[target].ref_sym) {
            ec_set_err(ec, "global mutable state");
            return;
        }
        write_indent(out, depth);
        write_lean_ident(out, text_of(db, db.nodes[target].span));
        out.append(" := ");
        out.append(val);
        out.append("\n");
        return;
    }
    if tk == AstKind.FieldExpr {
        let base_n = db.nodes[target].first;
        let field = trim_ascii_ws(text_of(db, db.nodes[target].aux_span));
        var wrapped: u8[..4096] = [];
        {
            var bv: u8[>..] = [];
            write_inline_expr(db, st, base_n, bv, false);
            var wb: u8[>..] = [];
            build_field_expr_str(bv[..], field, val, wb);
            bapp(ec, wrapped, wb[..]);
        }
        emit_lvalue_node_set(db, st, ec, base_n, wrapped[..], depth, out);
        return;
    }
    if tk == AstKind.IndexExpr {
        let base_n = db.nodes[target].first;
        let idx_n = if base_n >= 0 { db.nodes[base_n].next } else { -1 };
        var tmp: u8[..64] = [];
        {
            var bv: u8[>..] = [];
            var iv: u8[>..] = [];
            emit_cond_val(db, st, ec, base_n, depth, out, bv);
            emit_cond_val(db, st, ec, idx_n, depth, out, iv);
            write_tmp_name(ec, tmp);
            write_indent(out, depth);
            out.append("let ");
            out.append(tmp[..]);
            out.append(" ← Hiss.set ");
            out.append(bv[..]);
            out.append(" (");
            out.append(iv[..]);
            out.append(") (");
            out.append(val);
            out.append(")\n");
        }
        emit_lvalue_node_set(db, st, ec, base_n, tmp[..], depth, out);
        return;
    }
    ec_set_err(ec, "assignment target");
}

fn emit_mut_ref_rebind_lhs(
    lhs_raw: const u8[:],
    is_let:  bool,
    is_mut:  bool,
    via_tmp: bool,
    callee:  const FnPlan,
    ec:      EmitCtx&,
    rt_buf:  u8[>..]&,
    rt_offs: i32[>..]&,
    rt_lens: i32[>..]&,
    tg_buf:  u8[>..]&,
    tg_offs: i32[>..]&,
    tg_lens: i32[>..]&,
    out:     u8[>..]&,
    first:   bool&,
) {
    if callee.ret_is_void { return; }
    if lhs_raw.len == 0 {
        for ri in callee.ret_count {
            if !first { out.append(", "); }
            out.append("_");
            first = false;
        }
        return;
    }
    var rest = lhs_raw;
    for step in inc_i64(lhs_raw.len) {
        let part, tail, has_comma = split_at_str(rest, ",");
        if !first { out.append(", "); }
        if is_let && !is_mut && !via_tmp {
            write_lean_ident(out, part);
        } else {
            var tb: u8[..64] = [];
            write_tmp_name(ec, tb);
            push_str_list(rt_buf, rt_offs, rt_lens, tb[..]);
            push_str_list(tg_buf, tg_offs, tg_lens, trim_ascii_ws(part));
            out.append(tb[..]);
        }
        first = false;
        if !has_comma { break; }
        rest = tail;
    }
}

// A call's `i`-th argument `arg`, lowered before the call where it needs
// it (needs_sc_lower), else inline, appended to `args`: held in a
// temporary where a later argument writes what it reads (hold_operand).
fn write_call_arg(
    db:    const CompilerDb&,
    st:    const AnalysisState&,
    ec:    EmitCtx&,
    call:  i32,
    arg:   i32,
    i:     i32,
    depth: i32,
    out:   u8[>..]&,
    args:  u8[>..]&,
) {
    var av: u8[>..] = [];
    let lowered = needs_sc_lower(db, st, arg);
    if lowered {
        lower_expr_to_val(db, st, ec, arg, depth, out, av);
    } else {
        write_inline_expr(db, st, arg, av, true);
    }
    var tmp: u8[..64] = [];
    let view = call_arg_is_view(db, st, call, arg, i);
    let held = hold_operand(db, st, ec, arg, db.nodes[arg].next, true, view, av[..], depth, out, tmp);
    if held {
        av.clear();
        av.append(tmp[..]);
    }
    // A limited array parameter checks the value against its capacity, as
    // a statement where the argument is lowered.
    let cap = call_arg_fit_cap(db, st, call, arg, i);
    if cap >= 0 && (lowered || held) {
        fit_lowered_dyn(ec, depth, out, cap, av);
        args.append(av[..]);
        return;
    }
    if cap >= 0 {
        write_fit_check(args, av[..], cap);
        return;
    }
    let paren = lowered && !held;
    if paren { args.append("("); }
    args.append(av[..]);
    if paren { args.append(")"); }
}

fn write_mut_ref_rebind_call(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    lhs_raw: const u8[:],
    is_let:  bool,
    depth:   i32,
    out:     u8[>..]&,
    is_mut:  bool = false,
) -> bool {
    guard node_id >= 0 && (db.nodes[node_id].kind == AstKind.CallExpr || db.nodes[node_id].kind == AstKind.UfcsCallExpr) else {
        return false;
    }
    let pidx = find_plan_by_node(db, st, node_id);
    guard pidx >= 0 && st.plans[pidx].mut_ref_count > 0 else { return false; }
    let callee = st.plans[pidx];
    // The result widened to the binding's type (`let x: u64 = f(r)` with f
    // returning u32): bound to a temporary, then cast, as write_inline_expr
    // casts a call without mutable refs.
    let coerce = db.nodes[node_id].coerce_ty;
    if is_float_ty(coerce) && callee.ret_count == 1 {
        ec_set_err(ec, "float widening on mut-ref call");
        return true;
    }
    let cast_ret = coerce != TyKind.Unknown && is_int_ty(coerce) && callee.ret_count == 1;
    var mr_buf:   u8[>..]  = [];
    var mr_offs:  i32[>..] = [];
    var mr_lens:  i32[>..] = [];
    var mr_nodes: i32[>..] = [];
    collect_mut_ref_bindings_dyn(db, st, ec, node_id, pidx, mr_buf, mr_offs, mr_lens, mr_nodes);
    var call_args: u8[>..] = [];
    var acur = db.nodes[node_id].first;
    var ai: i32 = 0;
    for step in db.nodes.len {
        guard acur >= 0 && acur < db.nodes.len else { break; }
        call_args.append(" ");
        write_call_arg(db, st, ec, node_id, acur, ai, depth, out, call_args);
        ai = inc_i32(ai);
        acur = db.nodes[acur].next;
    }
    write_default_args(db, st, node_id, pidx, call_args);
    var rt_buf:  u8[>..]  = [];
    var rt_offs: i32[>..] = [];
    var rt_lens: i32[>..] = [];
    var tg_buf:  u8[>..]  = [];
    var tg_offs: i32[>..] = [];
    var tg_lens: i32[>..] = [];
    write_indent(out, depth);
    out.append("let ");
    let total_outs = add_i32(callee.ret_count, mr_offs.len as i32);
    if total_outs > 1 { out.append("("); }
    var first = true;
    emit_mut_ref_rebind_lhs(
        lhs_raw, is_let, is_mut, cast_ret, callee, ec,
        rt_buf, rt_offs, rt_lens, tg_buf, tg_offs, tg_lens, out, first,
    );
    for i in mr_offs.len {
        if !first { out.append(", "); }
        out.append(get_str_list(mr_buf[..], mr_offs[..], mr_lens[..], i));
        first = false;
    }
    if total_outs > 1 { out.append(")"); }
    out.append(if callee.may_abort { " ← " } else { " := " });
    write_plan_ident(db, st, pidx, out);
    out.append(call_args[..]);
    out.append("\n");
    for i in mr_offs.len {
        let tmp = get_str_list(mr_buf[..], mr_offs[..], mr_lens[..], i);
        emit_lvalue_node_set(db, st, ec, mr_nodes[i], tmp, depth, out);
    }
    for i in rt_offs.len {
        let tgt = get_str_list(tg_buf[..], tg_offs[..], tg_lens[..], i);
        if tgt == "_" { continue; }
        write_indent(out, depth);
        if is_let { out.append(if is_mut { "let mut " } else { "let " }); }
        write_lean_ident(out, tgt);
        out.append(" := ");
        let tmp = get_str_list(rt_buf[..], rt_offs[..], rt_lens[..], i);
        if cast_ret && i == 0 {
            out.append("(Hiss.cast ");
            out.append(tmp);
            out.append(" : ");
            out.append(lean_ty_kind_name(coerce));
            out.append(")");
        } else {
            out.append(tmp);
        }
        out.append("\n");
    }
    return true;
}

recursive fn if_expr_has_return(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if db.nodes[node_id].kind == AstKind.ReturnStmt { return true; }
    if db.nodes[node_id].kind != AstKind.IfExpr { return false; }
    let cond_n = db.nodes[node_id].first;
    let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
    return if_expr_has_return(db, then_n) || if_expr_has_return(db, else_n);
}

recursive fn write_if_expr_into_var(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    lhs_raw: const u8[:],
    depth:   i32,
    is_else: bool,
    out:     u8[>..]&,
) {
    let cond_n = db.nodes[node_id].first;
    let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
    {
        var cv: u8[>..] = [];
        emit_cond_val(db, st, ec, cond_n, depth, out, cv);
        write_indent(out, depth);
        out.append(if is_else { "else if " } else { "if " });
        out.append(cv[..]);
        out.append(" then\n");
    }
    if then_n >= 0 && db.nodes[then_n].kind == AstKind.ReturnStmt {
        write_return_stmt(db, st, ec, then_n, add_i32(depth, 1), out);
    } else if then_n >= 0 && if_expr_has_return(db, then_n) {
        write_if_expr_into_var(db, st, ec, then_n, lhs_raw, add_i32(depth, 1), false, out);
    } else {
        var tv: u8[>..] = [];
        emit_cond_val(db, st, ec, then_n, add_i32(depth, 1), out, tv);
        write_indent(out, add_i32(depth, 1));
        write_lean_ident(out, lhs_raw);
        out.append(" := ");
        out.append(tv[..]);
        out.append("\n");
    }
    if else_n >= 0 {
        if db.nodes[else_n].kind == AstKind.IfExpr && if_expr_has_return(db, else_n) {
            write_if_expr_into_var(db, st, ec, else_n, lhs_raw, depth, true, out);
        } else {
            write_indent(out, depth);
            out.append("else\n");
            if db.nodes[else_n].kind == AstKind.ReturnStmt {
                write_return_stmt(db, st, ec, else_n, add_i32(depth, 1), out);
            } else {
                var ev: u8[>..] = [];
                emit_cond_val(db, st, ec, else_n, add_i32(depth, 1), out, ev);
                write_indent(out, add_i32(depth, 1));
                write_lean_ident(out, lhs_raw);
                out.append(" := ");
                out.append(ev[..]);
                out.append("\n");
            }
        }
    }
}

fn rhs_needs_bool_ann(db: const CompilerDb&, rhs: i32) -> bool {
    guard rhs >= 0 && rhs < db.nodes.len else { return false; }
    let rk = db.nodes[rhs].kind;
    let op = db.nodes[rhs].op_tok;
    if rk == AstKind.BinaryExpr && is_relational_op(op) { return true; }
    return rk == AstKind.IfExpr && db.nodes[rhs].ty_kind == TyKind.Bool;
}

// The integer type of a `let` or `var` without a written type, where Lean
// would not infer it: from an untyped constant expression (`var x = -1;`,
// `1 - 2`, `'a'`), Lean would make Nat or Int, which do not wrap, where Goose
// has an i64, or a u64 above i64.max (goose_spec.md §3.1). From `default`
// (an `if` with a returning arm) Lean has nothing to go on.
fn untyped_let_int_ann(db: const CompilerDb&, node_id: i32, rhs: i32, from_default: bool) -> const u8[:] {
    let tk = db.nodes[node_id].ty_kind;
    guard is_int_ty(tk) && slice_find(text_of(db, db.nodes[node_id].span), ",") < 0 else { return ""; }
    guard from_default || !int_expr_types_itself(db, rhs) else { return ""; }
    return lean_ty_kind_name(tk);
}

// Whether a `let` binds a name the function writes: `let xs = [1, 2];`
// passed to a mutable slice parameter, a copy Lean must bind `let mut`;
// not when a later declaration in its scope shadows the name, which Lean
// refuses for a `let mut`.
fn let_binds_written(db: const CompilerDb&, ec: const EmitCtx&, node_id: i32, lhs_raw: const u8[:]) -> bool {
    var rest = lhs_raw;
    for step in inc_i64(lhs_raw.len) {
        let part, tail, has_comma = split_at_str(rest, ",");
        let n = trim_ascii_ws(part);
        if str_in_list(ec.written, n) && !later_declares_name(db, node_id, n) { return true; }
        if !has_comma { break; }
        rest = tail;
    }
    return false;
}

// After a `let`/`var` or an assignment of a limited array `T[..k]` from a
// value that may be longer, the check that Goose makes while it builds the
// array (bounded_fit_cap): `x := (← Hiss.toBounded x k)`, or a new `let`
// for an immutable binding.
fn write_fit_after(name: const u8[:], cap: i32, rebind: bool, depth: i32, out: u8[>..]&) {
    guard cap >= 0 else { return; }
    write_indent(out, depth);
    if rebind {
        out.append("let ");
        write_lean_ident(out, name);
        out.append(" ← Hiss.toBounded ");
        write_lean_ident(out, name);
    } else {
        write_lean_ident(out, name);
        out.append(" := (← Hiss.toBounded ");
        write_lean_ident(out, name);
    }
    out.append(" ");
    format_int(out, cap);
    out.append(if rebind { "\n" } else { ")\n" });
}

fn write_let_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    write_let_stmt_value(db, st, ec, node_id, depth, out);
    let lhs_raw = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let is_mut = db.nodes[node_id].op_tok == TOK_VAR || let_binds_written(db, ec, node_id, lhs_raw);
    let rhs = db.nodes[node_id].first;
    let via_mut = rhs >= 0 && rhs < db.nodes.len && db.nodes[rhs].kind == AstKind.IfExpr && if_expr_has_return(db, rhs);
    write_fit_after(lhs_raw, let_fit_cap(db, node_id), !is_mut && !via_mut, depth, out);
}

fn write_let_stmt_value(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    let rhs = db.nodes[node_id].first;
    let lhs_raw = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let is_mut = db.nodes[node_id].op_tok == TOK_VAR || let_binds_written(db, ec, node_id, lhs_raw);
    if write_mut_ref_rebind_call(db, st, ec, rhs, lhs_raw, true, depth, out, is_mut) {
        return;
    }
    // A local without a value (`var b: Big;`) is assigned before any read
    // (goose_spec.md §4.4): any value of its type will do. It was written
    // `0`, whatever the type.
    let ann0 = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
    if rhs < 0 && ann0.len > 0 {
        write_indent(out, depth);
        out.append(if is_mut { "let mut " } else { "let " });
        write_let_lhs(out, lhs_raw);
        out.append(" : ");
        write_lean_type_sym(db, st, db.nodes[node_id].aux_span.file_id, ann0, out);
        out.append(" := default\n");
        return;
    }
    if rhs >= 0 && db.nodes[rhs].kind == AstKind.IfExpr && if_expr_has_return(db, rhs) {
        write_indent(out, depth);
        out.append("let mut ");
        write_let_lhs(out, lhs_raw);
        let ann = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
        let int_ann = untyped_let_int_ann(db, node_id, rhs, true);
        if ann.len > 0 {
            out.append(" : ");
            write_lean_type_sym(db, st, db.nodes[node_id].aux_span.file_id, ann, out);
        } else if int_ann.len > 0 {
            out.append(" : ");
            out.append(int_ann);
        }
        out.append(" := default\n");
        write_if_expr_into_var(db, st, ec, rhs, lhs_raw, depth, false, out);
        return;
    }
    var rv: u8[>..] = [];
    emit_cond_val(db, st, ec, rhs, depth, out, rv);
    write_indent(out, depth);
    out.append(if is_mut { "let mut " } else { "let " });
    write_let_lhs(out, lhs_raw);
    let ann = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
    let int_ann = untyped_let_int_ann(db, node_id, rhs, false);
    if ann.len > 0 {
        out.append(" : ");
        write_lean_type_sym(db, st, db.nodes[node_id].aux_span.file_id, ann, out);
    } else if int_ann.len > 0 {
        out.append(" : ");
        out.append(int_ann);
    } else if db.nodes[node_id].ty_kind == TyKind.Bool && slice_find(lhs_raw, ",") < 0 && rhs_needs_bool_ann(db, rhs) {
        out.append(" : Bool");
    }
    out.append(" := ");
    out.append(rv[..]);
    out.append("\n");
}

fn write_field_assign_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    lhs:     const u8[:],
    op:      u8,
    rhs:     i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    let dot = find_last_top_dot_str(lhs);
    guard dot > 0 && inc_i64(dot) < lhs.len else {
        ec_set_err(ec, "invalid field assignment");
        return;
    }
    let base = trim_ascii_ws(lhs[..dot]);
    let field = trim_ascii_ws(lhs[inc_i64(dot)..]);
    if op == TOK_ASSIGN {
        var rv: u8[>..] = [];
        emit_cond_val(db, st, ec, rhs, depth, out, rv);
        let cap = assign_fit_cap(db, node_id);
        if cap >= 0 {
            var fv: u8[>..] = [];
            write_fit_check(fv, rv[..], cap);
            write_field_update(out, base, field, fv[..], depth);
            return;
        }
        write_field_update(out, base, field, rv[..], depth);
        return;
    }
    let bin_op = compound_to_bin_op(op);
    var old: u8[>..] = [];
    write_lean_ident(old, base);
    old.append(".");
    write_lean_member_ident(old, field);
    var rv: u8[>..] = [];
    if op != TOK_INC && op != TOK_DEC {
        let root, _, _ = next_assign_target(lhs, 0);
        hold_written_old(db, st, ec, rhs, root, depth, out, old);
        emit_cond_val(db, st, ec, rhs, depth, out, rv);
    } else {
        rv.append("1");
    }
    let dbg_fn = if st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
        debug_bin_helper(bin_op)
    } else {
        ""
    };
    if is_float_ty(db.nodes[node_id].ty_kind) && (bin_op == TOK_DIV || bin_op == TOK_MOD) {
        var fexpr: u8[>..] = [];
        fexpr.append(float_or_int_div_fn(bin_op, true));
        fexpr.append(old[..]);
        fexpr.append(if bin_op == TOK_DIV { " / (" } else { " (" });
        fexpr.append(rv[..]);
        fexpr.append(")");
        write_field_update(out, base, field, fexpr[..], depth);
        return;
    }
    if dbg_fn.len > 0 || bin_op == TOK_DIV || bin_op == TOK_MOD {
        var tmp: u8[..64] = [];
        write_tmp_name(ec, tmp);
        write_indent(out, depth);
        out.append("let ");
        out.append(tmp[..]);
        out.append(" ← ");
        if dbg_fn.len > 0 { out.append(dbg_fn); }
        else { out.append(if bin_op == TOK_DIV { "Hiss.div" } else { "Hiss.emod" }); }
        out.append(" ");
        out.append(old[..]);
        out.append(" (");
        out.append(rv[..]);
        out.append(")\n");
        write_field_update(out, base, field, tmp[..], depth);
        return;
    }
    var expr: u8[>..] = [];
    if bin_op == TOK_SHL || bin_op == TOK_SHR {
        expr.append(if bin_op == TOK_SHL { "Hiss.shl " } else { "Hiss.shr " });
        expr.append(old[..]);
        expr.append(" (");
        expr.append(rv[..]);
        expr.append(")");
    } else {
        expr.append(old[..]);
        if !write_lean_bin_op_checked(expr, bin_op) {
            ec_set_err(ec, "compound operator");
        }
        expr.append("(");
        expr.append(rv[..]);
        expr.append(")");
    }
    write_field_update(out, base, field, expr[..], depth);
}

fn write_index_assign_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    let op = db.nodes[node_id].op_tok;
    let is_incdec = op == TOK_INC || op == TOK_DEC;
    let rhs = if is_incdec { -1 } else { db.nodes[node_id].first };
    let base = if is_incdec { db.nodes[node_id].first } else if rhs >= 0 { db.nodes[rhs].next } else { -1 };
    let idx = if base >= 0 { db.nodes[base].next } else { -1 };
    guard base >= 0 && idx >= 0 else { return; }
    var bv: u8[>..] = [];
    var iv: u8[>..] = [];
    var rv: u8[>..] = [];
    emit_cond_val(db, st, ec, base, depth, out, bv);
    emit_cond_val(db, st, ec, idx, depth, out, iv);
    // Goose resolves the element before the right-hand side runs
    // (goose_spec.md §2).
    if rhs >= 0 { hold_operand_dyn(db, st, ec, idx, rhs, false, false, depth, out, iv); }
    if is_incdec { rv.append("1"); }
    else { emit_cond_val(db, st, ec, rhs, depth, out, rv); }
    var set_val: u8[>..] = [];
    if op == TOK_ASSIGN {
        set_val.append(rv[..]);
    } else {
        var old_tmp: u8[..64] = [];
        write_tmp_name(ec, old_tmp);
        write_indent(out, depth);
        out.append("let ");
        out.append(old_tmp[..]);
        out.append(" ← Hiss.get ");
        out.append(bv[..]);
        out.append(" (");
        out.append(iv[..]);
        out.append(")\n");
        let bin_op = compound_to_bin_op(op);
        set_val.append(old_tmp[..]);
        if !write_lean_bin_op_checked(set_val, bin_op) {
            ec_set_err(ec, "index compound operator");
        }
        set_val.append("(");
        set_val.append(rv[..]);
        set_val.append(")");
    }
    if db.nodes[base].kind == AstKind.Ident && op == TOK_ASSIGN {
        if is_global_var_sym(db, db.nodes[base].ref_sym) {
            ec_set_err(ec, "global mutable state");
            return;
        }
        write_indent(out, depth);
        write_lean_ident(out, text_of(db, db.nodes[base].span));
        out.append(" := (← Hiss.set ");
        out.append(bv[..]);
        out.append(" (");
        out.append(iv[..]);
        out.append(") (");
        out.append(set_val[..]);
        out.append("))\n");
        return;
    }
    var tmp: u8[..64] = [];
    write_tmp_name(ec, tmp);
    write_indent(out, depth);
    out.append("let ");
    out.append(tmp[..]);
    out.append(" ← Hiss.set ");
    out.append(bv[..]);
    out.append(" (");
    out.append(iv[..]);
    out.append(") (");
    out.append(set_val[..]);
    out.append(")\n");
    emit_lvalue_node_set(db, st, ec, base, tmp[..], depth, out);
}

fn write_multi_assign_stmt(
    lhs:   const u8[:],
    rv:    const u8[:],
    ec:    EmitCtx&,
    depth: i32,
    out:   u8[>..]&,
) {
    var t_buf:  u8[>..]  = [];
    var t_offs: i32[>..] = [];
    var t_lens: i32[>..] = [];
    var g_buf:  u8[>..]  = [];
    var g_offs: i32[>..] = [];
    var g_lens: i32[>..] = [];
    var rest = lhs;
    for step in inc_i64(lhs.len) {
        let part, tail, has_comma = split_at_str(rest, ",");
        var tb: u8[..64] = [];
        write_tmp_name(ec, tb);
        push_str_list(t_buf, t_offs, t_lens, tb[..]);
        push_str_list(g_buf, g_offs, g_lens, trim_ascii_ws(part));
        if !has_comma { break; }
        rest = tail;
    }
    write_indent(out, depth);
    out.append("let (");
    for i in t_offs.len {
        if i > 0 { out.append(", "); }
        out.append(get_str_list(t_buf[..], t_offs[..], t_lens[..], i));
    }
    out.append(") := ");
    out.append(rv);
    out.append("\n");
    for i in t_offs.len {
        let tgt = get_str_list(g_buf[..], g_offs[..], g_lens[..], i);
        if tgt == "_" { continue; }
        write_indent(out, depth);
        write_lean_ident(out, tgt);
        out.append(" := ");
        out.append(get_str_list(t_buf[..], t_offs[..], t_lens[..], i));
        out.append("\n");
    }
}

// What a compound `/=` or `%=` writes before its operands: Hiss.div or
// Hiss.emod on integers; on floats nothing for IEEE division, Hiss.fmod for
// `%` (goose_spec.md §6.1).
fn float_or_int_div_fn(op: u8, is_flt: bool) -> const u8[:] {
    if is_flt { return if op == TOK_MOD { "Hiss.fmod " } else { "" }; }
    return if op == TOK_DIV { "Hiss.div " } else { "Hiss.emod " };
}

// The old value `old` that a compound assignment combines with its
// right-hand side: held in a temporary (`let _hN := x`) where that side
// writes the variable `root` the assignment writes into, since Goose reads
// the old value first (goose_spec.md §2).
fn hold_written_old(
    db:    const CompilerDb&,
    st:    const AnalysisState&,
    ec:    EmitCtx&,
    rhs:   i32,
    root:  const u8[:],
    depth: i32,
    out:   u8[>..]&,
    old:   u8[>..]&,
) {
    guard operand_writes_name(db, st, rhs, root) else { return; }
    var tmp: u8[..64] = [];
    write_tmp_name(ec, tmp);
    write_indent(out, depth);
    out.append("let ");
    out.append(tmp[..]);
    out.append(" := ");
    out.append(old[..]);
    out.append("\n");
    old.clear();
    old.append(tmp[..]);
}

fn write_compound_assign_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    lhs:     const u8[:],
    op:      u8,
    rhs:     i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    let bin_op = compound_to_bin_op(op);
    // The old value, which Goose reads before the right-hand side runs
    // (goose_spec.md §2): held first where that side writes the variable.
    var old: u8[>..] = [];
    write_lean_ident(old, lhs);
    var rv: u8[>..] = [];
    if op != TOK_INC && op != TOK_DEC {
        hold_written_old(db, st, ec, rhs, lhs, depth, out, old);
        emit_cond_val(db, st, ec, rhs, depth, out, rv);
    } else {
        rv.append("1");
    }
    write_indent(out, depth);
    write_lean_ident(out, lhs);
    out.append(" := ");
    let dbg_fn = if st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
        debug_bin_helper(bin_op)
    } else {
        ""
    };
    if dbg_fn.len > 0 {
        out.append("(← ");
        out.append(dbg_fn);
        out.append(" ");
        out.append(old[..]);
        out.append(" (");
        out.append(rv[..]);
        out.append("))\n");
        return;
    }
    if bin_op == TOK_DIV || bin_op == TOK_MOD {
        let is_flt = is_float_ty(db.nodes[node_id].ty_kind);
        out.append(if !is_flt { "(← " } else { "" });
        out.append(float_or_int_div_fn(bin_op, is_flt));
        out.append(old[..]);
        out.append(if is_flt && bin_op == TOK_DIV { " / (" } else { " (" });
        out.append(rv[..]);
        out.append(if is_flt { ")\n" } else { "))\n" });
        return;
    }
    if bin_op == TOK_SHL || bin_op == TOK_SHR {
        out.append(if bin_op == TOK_SHL { "Hiss.shl " } else { "Hiss.shr " });
        out.append(old[..]);
        out.append(" (");
        out.append(rv[..]);
        out.append(")\n");
        return;
    }
    out.append(old[..]);
    if !write_lean_bin_op_checked(out, bin_op) {
        ec_set_err(ec, "compound operator");
    }
    out.append("(");
    out.append(rv[..]);
    out.append(")\n");
}

fn write_assign_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    if is_global_var_sym(db, db.nodes[node_id].ref_sym) {
        ec_set_err(ec, "global mutable state");
        return;
    }
    let lhs = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let op = db.nodes[node_id].op_tok;
    let rhs = db.nodes[node_id].first;
    if (db.nodes[node_id].flags & ASSIGN_FLAG_INDEX) != 0 {
        write_index_assign_stmt(db, st, ec, node_id, depth, out);
        return;
    }
    if (db.nodes[node_id].flags & ASSIGN_FLAG_FIELD) != 0 {
        write_field_assign_stmt(db, st, ec, node_id, lhs, op, rhs, depth, out);
        return;
    }
    if op == TOK_ASSIGN {
        if write_mut_ref_rebind_call(db, st, ec, rhs, lhs, false, depth, out) {
            write_fit_after(lhs, assign_fit_cap(db, node_id), false, depth, out);
            return;
        }
        var rv: u8[>..] = [];
        emit_cond_val(db, st, ec, rhs, depth, out, rv);
        if slice_find(lhs, ",") >= 0 {
            write_multi_assign_stmt(lhs, rv[..], ec, depth, out);
            return;
        }
        write_indent(out, depth);
        write_lean_ident(out, lhs);
        out.append(" := ");
        out.append(rv[..]);
        out.append("\n");
        write_fit_after(lhs, assign_fit_cap(db, node_id), false, depth, out);
        return;
    }
    write_compound_assign_stmt(db, st, ec, node_id, lhs, op, rhs, depth, out);
}

recursive fn emit_defers_down_to(
    db:    const CompilerDb&,
    st:    const AnalysisState&,
    ec:    EmitCtx&,
    mark:  i64,
    depth: i32,
    out:   u8[>..]&,
) {
    guard !ec.in_defer && ec.defer_nodes.len > mark else { return; }
    ec.in_defer = true;
    let count = sub_i64(ec.defer_nodes.len, mark);
    for step in count {
        let di = sub_i64(dec_i64(ec.defer_nodes.len), step);
        write_block_stmts(db, st, ec, ec.defer_nodes[di], depth, out, false);
    }
    ec.in_defer = false;
}

fn emit_return_vals(ec: const EmitCtx&, vals: const u8[:], total: i32, depth: i32, out: u8[>..]&) {
    var combined: u8[>..] = [];
    combined.append(vals);
    var n = total;
    let mr_n = ec_mr_count(ec);
    for i in mr_n {
        if n > 0 { combined.append(", "); }
        write_lean_ident(combined, ec_mr_at(ec, i));
        n = inc_i32(n);
    }
    write_indent(out, depth);
    if n == 0 {
        out.append("return ()\n");
    } else if n == 1 {
        out.append("return ");
        out.append(combined[..]);
        out.append("\n");
    } else {
        out.append("return (");
        out.append(combined[..]);
        out.append(")\n");
    }
}

recursive fn write_return_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    if (db.nodes[node_id].flags & RET_FLAG_FROM) != 0 {
        ec_set_err(ec, "return ... from target");
        return;
    }
    emit_return_writebacks(db, st, ec, depth, out);
    let c0 = db.nodes[node_id].first;
    let has_defers = !ec.in_defer && ec.defer_nodes.len > 0;
    if has_defers {
        var r_ids: i32[..64] = [];
        var cur = c0;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            var tid: i32 = 0;
            {
                var ev: u8[>..] = [];
                emit_cond_val(db, st, ec, cur, depth, out, ev);
                fit_lowered_dyn(ec, depth, out, result_fit_cap(db, ec.fn_node, r_ids.len as i32, cur), ev);
                tid = ec.tmp_counter;
                var tb: u8[..64] = [];
                write_tmp_name(ec, tb);
                write_indent(out, depth);
                out.append("let ");
                out.append(tb[..]);
                out.append(" := ");
                out.append(ev[..]);
                out.append("\n");
            }
            if r_ids.len < r_ids.cap {
                r_ids.push(tid);
            } else {
                ec.buf_overflow = true;
            }
            cur = db.nodes[cur].next;
        }
        emit_defers_down_to(db, st, ec, 0, depth, out);
        var vals:  u8[>..] = [];
        var total: i32     = 0;
        for i in r_ids.len {
            if total > 0 { vals.append(", "); }
            vals.append("_h");
            format_int(vals, r_ids[i]);
            total = inc_i32(total);
        }
        emit_return_vals(ec, vals[..], total, depth, out);
        return;
    }
    var vals:  u8[>..] = [];
    var total: i32     = 0;
    var cur = c0;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        var ev: u8[>..] = [];
        emit_cond_val(db, st, ec, cur, depth, out, ev);
        // A later value does not change an earlier one (goose_spec.md
        // §7.3), unless that one is a slice or reference.
        let view = dest_is_view(fn_result_desc(db, ec.fn_node, total));
        hold_operand_dyn(db, st, ec, cur, db.nodes[cur].next, true, view, depth, out, ev);
        fit_lowered_dyn(ec, depth, out, result_fit_cap(db, ec.fn_node, total, cur), ev);
        if total > 0 { vals.append(", "); }
        vals.append(ev[..]);
        total = inc_i32(total);
        cur = db.nodes[cur].next;
    }
    emit_return_vals(ec, vals[..], total, depth, out);
}

fn emit_i64_bound(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    buf:     u8[>..]&,
) {
    var raw: u8[>..] = [];
    emit_cond_val(db, st, ec, node_id, depth, out, raw);
    let tk = if node_id >= 0 && node_id < db.nodes.len { db.nodes[node_id].ty_kind } else { TyKind.I64 };
    let nk = if node_id >= 0 && node_id < db.nodes.len { db.nodes[node_id].kind } else { AstKind.Ident };
    buf.clear();
    if is_int_ty(tk) && tk != TyKind.I64 && nk != AstKind.IntLit && nk != AstKind.CharLit {
        buf.append("Hiss.cast (");
        buf.append(raw[..]);
        buf.append(") : Int64");
        return;
    }
    buf.append(raw[..]);
}

// Writes the binder of the `for &x` loop at write-back entry `wi` into the
// element it was read from (`xs := (xs).set! _h0 x`, or through a field
// path): Goose writes through the reference at once, so before every exit
// from an iteration.
fn emit_for_ref_writeback(db: const CompilerDb&, st: const AnalysisState&, ec: EmitCtx&, wi: i64, depth: i32, out: u8[>..]&) {
    let iter_n = ec.wb_nodes[wi];
    var val: u8[>..] = [];
    val.append("(");
    write_inline_expr(db, st, iter_n, val, false);
    val.append(").set! ");
    val.append(get_str_list(ec.wb_buf[..], ec.wb_offs[..], ec.wb_lens[..], add_i64(wi, wi)));
    val.append(" ");
    write_lean_ident(val, get_str_list(ec.wb_buf[..], ec.wb_offs[..], ec.wb_lens[..], inc_i64(add_i64(wi, wi))));
    emit_lvalue_node_set(db, st, ec, iter_n, val[..], depth, out);
}

// Before `break` or `continue`: the innermost loop's write-back, if it is a
// `for &x` loop that has one.
fn emit_loop_exit_writeback(db: const CompilerDb&, st: const AnalysisState&, ec: EmitCtx&, depth: i32, out: u8[>..]&) {
    guard ec.wb_nodes.len > 0 else { return; }
    let top = dec_i64(ec.wb_nodes.len);
    if ec.wb_loops[top] == ec.loop_defer_marks.len {
        emit_for_ref_writeback(db, st, ec, top, depth, out);
    }
}

// Before `return`: the write-back of every enclosing `for &x` loop,
// innermost first.
fn emit_return_writebacks(db: const CompilerDb&, st: const AnalysisState&, ec: EmitCtx&, depth: i32, out: u8[>..]&) {
    let n = ec.wb_nodes.len;
    for step in n {
        emit_for_ref_writeback(db, st, ec, sub_i64(dec_i64(n), step), depth, out);
    }
}

// Drops the innermost write-back entry; wb_buf keeps its text (shrinking a
// byte buffer here would stop the callers sharing CompilerDb, §5.1).
fn pop_for_ref_writeback(ec: EmitCtx&) {
    guard ec.wb_nodes.len > 0 && ec.wb_offs.len >= 2 else { return; }
    let _ = ec.wb_nodes.pop();
    let _ = ec.wb_loops.pop();
    for step in 2 {
        let _ = ec.wb_offs.pop();
        let _ = ec.wb_lens.pop();
    }
}

// `for &x in xs` (or `for &x, i in xs`) whose body writes `x`: a loop over
// the indices, `x` a mutable copy of the element, written back to `xs` at
// the end of each iteration and before each exit from it. The sema allows
// it over a variable or field path only.
fn write_for_ref_loop(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    bn:      const u8[:],
    iname:   const u8[:],
    depth:   i32,
    out:     u8[>..]&,
) {
    let iter_n = db.nodes[node_id].first;
    let body_n = if iter_n >= 0 { db.nodes[iter_n].next } else { -1 };
    var idx_t: u8[..64] = [];
    {
        var iv: u8[>..] = [];
        emit_cond_val(db, st, ec, iter_n, depth, out, iv);
        write_tmp_name(ec, idx_t);
        write_indent(out, depth);
        out.append("for ");
        out.append(idx_t[..]);
        out.append(" in [0 : (");
        out.append(iv[..]);
        out.append(").size] do\n");
        write_indent(out, add_i32(depth, 1));
        out.append("let mut ");
        write_lean_ident(out, bn);
        out.append(" := ");
        if ec.in_abort_fn {
            out.append("(← Hiss.get ");
            out.append(iv[..]);
            out.append(" (Int64.ofNat ");
            out.append(idx_t[..]);
            out.append("))\n");
        } else {
            out.append("(");
            out.append(iv[..]);
            out.append(").getD ");
            out.append(idx_t[..]);
            out.append(" default\n");
        }
        if iname.len > 0 && iname != "_" {
            write_indent(out, add_i32(depth, 1));
            out.append("let ");
            write_lean_ident(out, iname);
            out.append(" : Int64 := Int64.ofNat ");
            out.append(idx_t[..]);
            out.append("\n");
        }
    }
    ec.loop_defer_marks.push(ec.defer_nodes.len as i32);
    push_str_list(ec.wb_buf, ec.wb_offs, ec.wb_lens, idx_t[..]);
    push_str_list(ec.wb_buf, ec.wb_offs, ec.wb_lens, bn);
    ec.wb_nodes.push(iter_n);
    ec.wb_loops.push(ec.loop_defer_marks.len as i32);
    write_block_stmts(db, st, ec, body_n, add_i32(depth, 1), out, false, dec_i64(ec.wb_nodes.len));
    pop_for_ref_writeback(ec);
    let _ = ec.loop_defer_marks.pop();
}

fn write_for_elem_loop(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    vraw:    const u8[:],
    vn:      const u8[:],
    depth:   i32,
    out:     u8[>..]&,
) {
    let flags = db.nodes[node_id].flags;
    let iter_n = db.nodes[node_id].first;
    let body_n = if iter_n >= 0 { db.nodes[iter_n].next } else { -1 };
    let is_idx = (flags & FOR_FLAG_ELEM_IDX) != 0;
    let braw, iraw, _ = split_at_str(vraw, ",");
    let bn_raw = trim_ascii_ws(if is_idx { braw } else { vn });
    let bn = if bn_raw.len > 1 && bn_raw[0] == '&' { trim_ascii_ws(bn_raw[1..]) } else { bn_raw };
    let iname = if is_idx { trim_ascii_ws(iraw) } else { "" };
    if (flags & FOR_FLAG_REF) != 0 && bn != "_" && field_path_root(db, iter_n) >= 0 && subtree_writes_root(db, st, body_n, bn, WRITES_ANY_ASSIGN) {
        write_for_ref_loop(db, st, ec, node_id, bn, iname, depth, out);
        return;
    }
    if is_idx {
        {
            var iv: u8[>..] = [];
            emit_cond_val(db, st, ec, iter_n, depth, out, iv);
            var pn: u8[..64] = [];
            write_tmp_name(ec, pn);
            write_indent(out, depth);
            out.append("for ");
            out.append(pn[..]);
            out.append(" in (");
            out.append(iv[..]);
            out.append(").zipIdx do\n");
            if bn != "_" {
                write_indent(out, add_i32(depth, 1));
                out.append("let ");
                write_lean_ident(out, bn);
                let etk = db.nodes[node_id].ty_kind;
                let esym = db.nodes[node_id].ty_sym;
                if is_scalar_ty_kind(etk) {
                    out.append(" : ");
                    out.append(lean_ty_kind_name(etk));
                } else if (etk == TyKind.Struct || etk == TyKind.Enum) && esym >= 0 && esym < db.symbols.len {
                    out.append(" : ");
                    write_lean_sym_ident(db, esym, sym_has_emitted_ns_collision(db, st, esym), out);
                }
                out.append(" := ");
                out.append(pn[..]);
                out.append(".1\n");
            }
            if iname != "_" {
                write_indent(out, add_i32(depth, 1));
                out.append("let ");
                write_lean_ident(out, iname);
                out.append(" : Int64 := Int64.ofNat ");
                out.append(pn[..]);
                out.append(".2\n");
            }
        }
        ec.loop_defer_marks.push(ec.defer_nodes.len as i32);
        write_block_stmts(db, st, ec, body_n, add_i32(depth, 1), out, false);
        let _ = ec.loop_defer_marks.pop();
        return;
    }
    {
        var iv: u8[>..] = [];
        emit_cond_val(db, st, ec, iter_n, depth, out, iv);
        write_indent(out, depth);
        out.append("for ");
        if vn == "_" { out.append("_"); } else { write_lean_ident(out, vn); }
        out.append(" in ");
        out.append(iv[..]);
        out.append(" do\n");
    }
    ec.loop_defer_marks.push(ec.defer_nodes.len as i32);
    write_block_stmts(db, st, ec, body_n, add_i32(depth, 1), out, false);
    let _ = ec.loop_defer_marks.pop();
}

// The start of a range `for`, which Goose evaluates once, before the end
// (goose_spec.md §2, §6.5), and hiss reads again in each iteration (`let i
// := lo + k`): held in a temporary where the end or the body writes a
// variable it reads.
fn hold_range_start(
    db:     const CompilerDb&,
    st:     const AnalysisState&,
    ec:     EmitCtx&,
    lo_n:   i32,
    hi_n:   i32,
    body_n: i32,
    depth:  i32,
    out:    u8[>..]&,
    lo_buf: u8[>..]&,
) {
    guard !is_tmp_val(lo_buf[..]) else { return; }
    guard operand_read_before_write(db, st, lo_n, hi_n, false) || operand_read_before_write(db, st, lo_n, body_n, false) else { return; }
    var tmp: u8[..64] = [];
    write_tmp_name(ec, tmp);
    write_indent(out, depth);
    out.append("let ");
    out.append(tmp[..]);
    out.append(" := (");
    out.append(lo_buf[..]);
    out.append(")\n");
    lo_buf.clear();
    lo_buf.append(tmp[..]);
}

fn write_for_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    let flags = db.nodes[node_id].flags;
    let vraw = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let vname, _, _ = split_at_str(vraw, ":");
    let vn_raw = trim_ascii_ws(vname);
    let vn = if vn_raw.len > 1 && vn_raw[0] == '&' { trim_ascii_ws(vn_raw[1..]) } else { vn_raw };
    if (flags & FOR_FLAG_ELEM) != 0 {
        write_for_elem_loop(db, st, ec, node_id, vraw, vn, depth, out);
        return;
    }
    let ltk = db.nodes[node_id].ty_kind;
    var body_n: i32 = -1;
    {
        var lo_buf: u8[>..] = [];
        var hi_buf: u8[>..] = [];
        if (flags & FOR_FLAG_TWO_ARG) != 0 {
            let lo_n = db.nodes[node_id].first;
            let hi_n = if lo_n >= 0 { db.nodes[lo_n].next } else { -1 };
            body_n = if hi_n >= 0 { db.nodes[hi_n].next } else { -1 };
            if ltk == TyKind.U64 { emit_cond_val(db, st, ec, lo_n, depth, out, lo_buf); }
            else { emit_i64_bound(db, st, ec, lo_n, depth, out, lo_buf); }
            hold_range_start(db, st, ec, lo_n, hi_n, body_n, depth, out, lo_buf);
            if ltk == TyKind.U64 { emit_cond_val(db, st, ec, hi_n, depth, out, hi_buf); }
            else { emit_i64_bound(db, st, ec, hi_n, depth, out, hi_buf); }
        } else {
            let hi_n = db.nodes[node_id].first;
            body_n = if hi_n >= 0 { db.nodes[hi_n].next } else { -1 };
            lo_buf.append("0");
            if ltk == TyKind.U64 { emit_cond_val(db, st, ec, hi_n, depth, out, hi_buf); }
            else { emit_i64_bound(db, st, ec, hi_n, depth, out, hi_buf); }
        }
        var kn: u8[>..] = [];
        fresh_tmp(ec, kn);
        write_indent(out, depth);
        out.append("for ");
        out.append(kn[..]);
        if ltk == TyKind.U64 {
            out.append(" in [0 : ((");
            out.append(hi_buf[..]);
            out.append(") : UInt64).toNat - ((");
            out.append(lo_buf[..]);
            out.append(") : UInt64).toNat] do\n");
        } else {
            out.append(" in [0 : Hiss.rangeCount (");
            out.append(lo_buf[..]);
            out.append(") (");
            out.append(hi_buf[..]);
            out.append(")] do\n");
        }
        if vn != "_" {
            write_indent(out, add_i32(depth, 1));
            out.append("let ");
            write_lean_ident(out, vn);
            if ltk == TyKind.U64 {
                out.append(" : UInt64 := (");
                out.append(lo_buf[..]);
                out.append(") + UInt64.ofNat ");
                out.append(kn[..]);
                out.append("\n");
            } else if is_int_ty(ltk) && ltk != TyKind.I64 {
                out.append(" : ");
                out.append(lean_ty_kind_name(ltk));
                out.append(" := Hiss.cast ((");
                out.append(lo_buf[..]);
                out.append(") + Int64.ofNat ");
                out.append(kn[..]);
                out.append(")\n");
            } else {
                out.append(" : Int64 := (");
                out.append(lo_buf[..]);
                out.append(") + Int64.ofNat ");
                out.append(kn[..]);
                out.append("\n");
            }
        }
    }
    ec.loop_defer_marks.push(ec.defer_nodes.len as i32);
    write_block_stmts(db, st, ec, body_n, add_i32(depth, 1), out, false);
    let _ = ec.loop_defer_marks.pop();
}

fn is_buf_recv_node(db: const CompilerDb&, recv: i32) -> bool {
    guard recv >= 0 && recv < db.nodes.len else { return false; }
    let tk = db.nodes[recv].ty_kind;
    return tk == TyKind.ByteBuf || tk == TyKind.GrowVec || tk == TyKind.GrowShrinkVec
        || tk == TyKind.BoundedVec || (db.nodes[recv].flags & IDENT_FLAG_BUF) != 0;
}

fn write_buf_method_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    name:    const u8[:],
    depth:   i32,
    out:     u8[>..]&,
) -> bool {
    let recv = db.nodes[node_id].first;
    guard is_buf_recv_node(db, recv) else { return false; }
    let arg0 = if recv >= 0 { db.nodes[recv].next } else { -1 };
    let arg1 = if arg0 >= 0 { db.nodes[arg0].next } else { -1 };
    var rv_buf: u8[>..] = [];
    write_inline_expr(db, st, recv, rv_buf, false);
    if name == "move_from" {
        var av: u8[>..] = [];
        emit_cond_val(db, st, ec, arg0, depth, out, av);
        write_indent(out, depth);
        out.append("Hiss.assert ((Hiss.len ");
        out.append(rv_buf[..]);
        out.append(") == (Hiss.len (");
        out.append(av[..]);
        out.append(")))\n");
        emit_lvalue_node_set(db, st, ec, recv, av[..], depth, out);
        return true;
    }
    var expr: u8[>..] = [];
    // Growth of a bounded `T[..N]` is checked against N (Goose aborts past
    // it); the sema skipped a receiver whose capacity is not known.
    let grows = name == "push" || name == "append" || (name == "resize" && arg1 >= 0);
    let cap = if grows && recv_is_bounded_buf(db, ec.fn_node, recv) { bounded_buf_cap(db, ec.fn_node, recv) } else { -1 };
    let is_mon = name == "pop" || name == "pop_n" || name == "resize" || cap >= 0;
    if name == "pop" {
        expr.append("Hiss.pop ");
        expr.append(rv_buf[..]);
    } else if name == "pop_n" {
        var av: u8[>..] = [];
        emit_cond_val(db, st, ec, arg0, depth, out, av);
        expr.append("Hiss.popN ");
        expr.append(rv_buf[..]);
        expr.append(" (");
        expr.append(av[..]);
        expr.append(")");
    } else if name == "clear" {
        expr.append("#[]");
    } else if name == "resize" {
        var av: u8[>..] = [];
        emit_cond_val(db, st, ec, arg0, depth, out, av);
        if arg1 >= 0 {
            var fv: u8[>..] = [];
            emit_cond_val(db, st, ec, arg1, depth, out, fv);
            expr.append(if cap >= 0 { "Hiss.resizeFillBounded " } else { "Hiss.resizeFill " });
            expr.append(rv_buf[..]);
            expr.append(" (");
            expr.append(av[..]);
            expr.append(") (");
            expr.append(fv[..]);
            expr.append(")");
            if cap >= 0 {
                expr.append(" ");
                format_int(expr, cap);
            }
        } else {
            expr.append("Hiss.resizeShrink ");
            expr.append(rv_buf[..]);
            expr.append(" (");
            expr.append(av[..]);
            expr.append(")");
        }
    } else if cap >= 0 {
        var av: u8[>..] = [];
        emit_cond_val(db, st, ec, arg0, depth, out, av);
        expr.append(if name == "push" { "Hiss.pushBounded " } else { "Hiss.appendBounded " });
        expr.append(rv_buf[..]);
        expr.append(" (");
        expr.append(av[..]);
        expr.append(") ");
        format_int(expr, cap);
    } else {
        var av: u8[>..] = [];
        emit_cond_val(db, st, ec, arg0, depth, out, av);
        expr.append(rv_buf[..]);
        expr.append(if name == "push" { ".push (" } else { " ++ (" });
        expr.append(av[..]);
        expr.append(")");
    }
    if db.nodes[recv].kind == AstKind.Ident && !is_global_var_sym(db, db.nodes[recv].ref_sym) {
        write_indent(out, depth);
        write_lean_ident(out, text_of(db, db.nodes[recv].span));
        out.append(if is_mon { " := (← " } else { " := " });
        out.append(expr[..]);
        out.append(if is_mon { ")\n" } else { "\n" });
        return true;
    }
    if is_mon {
        var tmp: u8[..64] = [];
        write_tmp_name(ec, tmp);
        write_indent(out, depth);
        out.append("let ");
        out.append(tmp[..]);
        out.append(" ← ");
        out.append(expr[..]);
        out.append("\n");
        emit_lvalue_node_set(db, st, ec, recv, tmp[..], depth, out);
        return true;
    }
    emit_lvalue_node_set(db, st, ec, recv, expr[..], depth, out);
    return true;
}

fn write_io_print_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    var child = db.nodes[node_id].first;
    if child < 0 {
        write_indent(out, depth);
        out.append("IO.println \"\"\n");
        return;
    }
    var expr: u8[>..] = [];
    var first = true;
    var ai: i32 = 0;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        var av: u8[>..] = [];
        emit_cond_val(db, st, ec, child, depth, out, av);
        let view = call_arg_is_view(db, st, node_id, child, ai);
        ai = inc_i32(ai);
        hold_operand_dyn(db, st, ec, child, db.nodes[child].next, true, view, depth, out, av);
        if !first { expr.append(" ++ "); }
        expr.append(printed_prefix(db, child));
        expr.append(av[..]);
        expr.append(printed_suffix(db, child));
        first = false;
        child = db.nodes[child].next;
    }
    write_indent(out, depth);
    out.append("IO.println (");
    out.append(expr[..]);
    out.append(")\n");
}

// format(out, a, b, ...) and exit(code) as statements, str(...) discarded
// (hiss lean --io; the sema checked their arguments). False for another
// call.
fn write_io_builtin_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) -> bool {
    let pidx = find_plan_by_node(db, st, node_id);
    if is_io_builtin_call(db, node_id, pidx, "exit") {
        var cv: u8[>..] = [];
        emit_cond_val(db, st, ec, db.nodes[node_id].first, depth, out, cv);
        write_indent(out, depth);
        out.append(exit_call_prefix());
        out.append(cv[..]);
        out.append(exit_call_suffix(db, node_id));
        out.append("\n");
        return true;
    }
    if is_io_builtin_call(db, node_id, pidx, "str") {
        var sv: u8[>..] = [];
        emit_cond_val(db, st, ec, node_id, depth, out, sv);
        write_indent(out, depth);
        out.append("let _ := ");
        out.append(sv[..]);
        out.append("\n");
        return true;
    }
    guard is_io_builtin_call(db, node_id, pidx, "format") else { return false; }
    let target = db.nodes[node_id].first;
    var val: u8[>..] = [];
    write_inline_expr(db, st, target, val, false);
    var child = if target >= 0 { db.nodes[target].next } else { -1 };
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        var av: u8[>..] = [];
        emit_cond_val(db, st, ec, child, depth, out, av);
        val.append(" ++ ");
        val.append(rendered_prefix(db, child));
        val.append(av[..]);
        val.append(rendered_suffix(db, child));
        child = db.nodes[child].next;
    }
    emit_lvalue_node_set(db, st, ec, target, val[..], depth, out);
    return true;
}

fn write_call_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    let k = db.nodes[node_id].kind;
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    if ec.in_io_fn && name == "print" && k == AstKind.CallExpr {
        write_io_print_stmt(db, st, ec, node_id, depth, out);
        return;
    }
    if write_io_builtin_stmt(db, st, ec, node_id, depth, out) { return; }
    if name == "assert" && k == AstKind.CallExpr {
        var cv: u8[>..] = [];
        emit_cond_val(db, st, ec, db.nodes[node_id].first, depth, out, cv);
        write_indent(out, depth);
        out.append("Hiss.assert (");
        out.append(cv[..]);
        out.append(")\n");
        return;
    }
    if (name == "abort" || name == "panic") && k == AstKind.CallExpr {
        write_indent(out, depth);
        out.append("Hiss.abort\n");
        return;
    }
    let copied = copy_builtin_arg(db, st, node_id);
    if copied >= 0 {
        var cv: u8[>..] = [];
        emit_cond_val(db, st, ec, copied, depth, out, cv);
        write_indent(out, depth);
        out.append("let _ := ");
        out.append(cv[..]);
        out.append("\n");
        return;
    }
    if k == AstKind.UfcsCallExpr
        && (name == "push" || name == "append" || name == "pop" || name == "pop_n"
            || name == "clear" || name == "resize" || name == "move_from") {
            if write_buf_method_stmt(db, st, ec, node_id, name, depth, out) { return; }
        }
    if write_mut_ref_rebind_call(db, st, ec, node_id, "", true, depth, out) { return; }
    let pidx = find_plan_by_node(db, st, node_id);
    let bname = if k == AstKind.CallExpr && pidx < 0 { lean_scalar_builtin_name(name) } else { "" };
    let monadic = is_abort_callee_node(db, st, node_id)
        || bname == "Hiss.div_euclid" || bname == "Hiss.rem" || bname == "Hiss.abort";
    var call_args: u8[>..] = [];
    var child = db.nodes[node_id].first;
    var ai: i32 = 0;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        call_args.append(" ");
        write_call_arg(db, st, ec, node_id, child, ai, depth, out, call_args);
        ai = inc_i32(ai);
        child = db.nodes[child].next;
    }
    if bname.len == 0 { write_default_args(db, st, node_id, pidx, call_args); }
    write_indent(out, depth);
    out.append(if monadic { "let _ ← " } else { "let _ := " });
    if bname.len > 0 { out.append(bname); }
    else if pidx >= 0 && pidx < st.plans.len { write_plan_ident(db, st, pidx, out); }
    else { write_lean_ident(out, name); }
    out.append(call_args[..]);
    out.append("\n");
}

recursive fn write_if_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    in_tail: bool = false,
) {
    let cond_n = db.nodes[node_id].first;
    let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
    {
        var cv: u8[>..] = [];
        emit_cond_val(db, st, ec, cond_n, depth, out, cv);
        write_indent(out, depth);
        out.append("if ");
        out.append(cv[..]);
        out.append(" then\n");
    }
    write_block_stmts(db, st, ec, then_n, add_i32(depth, 1), out, in_tail);
    if else_n >= 0 {
        write_indent(out, depth);
        out.append("else\n");
        if db.nodes[else_n].kind == AstKind.IfStmt {
            write_if_stmt(db, st, ec, else_n, add_i32(depth, 1), out, in_tail);
        } else {
            write_block_stmts(db, st, ec, else_n, add_i32(depth, 1), out, in_tail);
        }
    }
}

fn is_exhaustive_enum_match(db: const CompilerDb&, match_id: i32, scrut_sym: i32) -> bool {
    guard scrut_sym >= 0 && scrut_sym < db.symbols.len && db.symbols[scrut_sym].kind == SymKind.EnumSym else {
        return false;
    }
    let e_node = db.symbols[scrut_sym].decl_node;
    guard e_node >= 0 && e_node < db.nodes.len else { return false; }
    let scrut = db.nodes[match_id].first;
    guard scrut >= 0 && scrut < db.nodes.len else { return false; }
    var v = db.nodes[e_node].first;
    for step in db.nodes.len {
        guard v >= 0 && v < db.nodes.len else { return true; }
        let vname = trim_ascii_ws(text_of(db, db.nodes[v].span));
        var covered = false;
        var arm = db.nodes[scrut].next;
        for astep in db.nodes.len {
            guard arm >= 0 && arm < db.nodes.len else { break; }
            var rest = trim_ascii_ws(text_of(db, db.nodes[arm].span));
            for pstep in inc_i64(rest.len) {
                let part, tail, has_comma = split_match_pat(rest);
                let p = strip_ns_prefix(part);
                if p == "_" || p == vname { covered = true; break; }
                let _, after_dot, has_dot = split_at_str(p, ".");
                if has_dot && trim_ascii_ws(after_dot) == vname { covered = true; break; }
                if !has_comma { break; }
                rest = tail;
            }
            if covered { break; }
            arm = db.nodes[arm].next;
        }
        if !covered { return false; }
        v = db.nodes[v].next;
    }
    return false;
}

fn is_expr_like_node(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.IntLit || k == AstKind.FloatLit || k == AstKind.CharLit { return true; }
    if k == AstKind.BoolLit || k == AstKind.StringLit || k == AstKind.NullLit { return true; }
    if k == AstKind.SelfExpr || k == AstKind.Ident || k == AstKind.BinaryExpr { return true; }
    if k == AstKind.UnaryExpr || k == AstKind.CastExpr || k == AstKind.FieldExpr { return true; }
    if k == AstKind.IndexExpr || k == AstKind.SliceExpr || k == AstKind.StructLit { return true; }
    return k == AstKind.ArrayLit || k == AstKind.IfExpr || k == AstKind.BlockExpr;
}

recursive fn emit_tail_return_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    expr_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    let cap = if ec.ret_count == 1 { result_fit_cap(db, ec.fn_node, 0, expr_id) } else { -1 };
    if !ec.in_defer && ec.defer_nodes.len > 0 {
        var tb: u8[..64] = [];
        {
            var ev: u8[>..] = [];
            emit_cond_val(db, st, ec, expr_id, depth, out, ev);
            fit_lowered_dyn(ec, depth, out, cap, ev);
            write_tmp_name(ec, tb);
            write_indent(out, depth);
            out.append("let ");
            out.append(tb[..]);
            out.append(" := ");
            out.append(ev[..]);
            out.append("\n");
        }
        emit_defers_down_to(db, st, ec, 0, depth, out);
        emit_return_vals(ec, tb[..], 1, depth, out);
        return;
    }
    var ev: u8[>..] = [];
    emit_cond_val(db, st, ec, expr_id, depth, out, ev);
    fit_lowered_dyn(ec, depth, out, cap, ev);
    emit_return_vals(ec, ev[..], 1, depth, out);
}

fn write_match_arm_body(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    body:    i32,
    depth:   i32,
    out:     u8[>..]&,
    in_tail: bool,
) {
    if body >= 0 && body < db.nodes.len && db.nodes[body].kind == AstKind.Block {
        write_block_stmts(db, st, ec, body, depth, out, in_tail);
        return;
    }
    if is_expr_like_node(db, body) {
        if in_tail && !ec.ret_is_void {
            emit_tail_return_expr(db, st, ec, body, depth, out);
        } else {
            var ev: u8[>..] = [];
            emit_cond_val(db, st, ec, body, depth, out, ev);
            write_indent(out, depth);
            out.append("let _ := ");
            out.append(ev[..]);
            out.append("\n");
        }
        return;
    }
    write_stmt(db, st, ec, body, depth, out, in_tail);
}

fn match_has_variant_binder(db: const CompilerDb&, scrut: i32) -> bool {
    var arm = db.nodes[scrut].next;
    for step in db.nodes.len {
        guard arm >= 0 && arm < db.nodes.len else { break; }
        if arm_has_variant_binder(db, arm) { return true; }
        arm = db.nodes[arm].next;
    }
    return false;
}

recursive fn write_match_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    in_tail: bool = false,
) {
    let scrut = db.nodes[node_id].first;
    guard scrut >= 0 && scrut < db.nodes.len else { return; }
    let scrut_sym = if db.nodes[scrut].ty_kind == TyKind.Enum { db.nodes[scrut].ty_sym } else { -1 };
    let exhaustive = is_exhaustive_enum_match(db, node_id, scrut_sym);
    var arm_count: i32 = 0;
    var ac = db.nodes[scrut].next;
    for step in db.nodes.len {
        guard ac >= 0 && ac < db.nodes.len else { break; }
        arm_count = inc_i32(arm_count);
        ac = db.nodes[ac].next;
    }
    var stmp: u8[..64] = [];
    {
        var sv: u8[>..] = [];
        emit_cond_val(db, st, ec, scrut, depth, out, sv);
        write_tmp_name(ec, stmp);
        write_indent(out, depth);
        out.append("let ");
        out.append(stmp[..]);
        out.append(" := ");
        out.append(sv[..]);
        out.append("\n");
    }
    let use_native = match_has_variant_binder(db, scrut)
        || (arm_count > 16 && (is_pure_enum_match(db, node_id, scrut_sym) || is_pure_literal_match(db, node_id, true)));
    if use_native {
        write_indent(out, depth);
        out.append("match ");
        out.append(stmp[..]);
        out.append(" with\n");
        var arm = db.nodes[scrut].next;
        for idx in arm_count {
            guard arm >= 0 && arm < db.nodes.len else { break; }
            write_indent(out, depth);
            out.append("| ");
            write_lean_arm_pat(db, st, scrut_sym, arm, out);
            out.append(" =>\n");
            write_match_arm_body(db, st, ec, db.nodes[arm].first, add_i32(depth, 1), out, in_tail);
            arm = db.nodes[arm].next;
        }
        return;
    }
    var arm = db.nodes[scrut].next;
    var first = true;
    for idx in arm_count {
        guard arm >= 0 && arm < db.nodes.len else { break; }
        let is_else = is_pat_node_wild(db, arm) || (exhaustive && inc_i32(idx) == arm_count && !first);
        write_indent(out, depth);
        if is_else {
            out.append(if first { "if true then\n" } else { "else\n" });
            write_match_arm_body(db, st, ec, db.nodes[arm].first, add_i32(depth, 1), out, in_tail);
            break;
        }
        out.append(if first { "if " } else { "else if " });
        write_arm_pat_cond(db, st, scrut_sym, stmp[..], arm, out, db.nodes[scrut].ty_kind);
        out.append(" then\n");
        write_match_arm_body(db, st, ec, db.nodes[arm].first, add_i32(depth, 1), out, in_tail);
        first = false;
        arm = db.nodes[arm].next;
    }
}

fn is_unit_int_lit_node(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len && db.nodes[node_id].kind == AstKind.IntLit else {
        return false;
    }
    return trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == "1";
}

fn is_step_one_inc_of(db: const CompilerDb&, stmt_id: i32, var_name: const u8[:]) -> bool {
    guard stmt_id >= 0 && stmt_id < db.nodes.len && db.nodes[stmt_id].kind == AstKind.AssignStmt else {
        return false;
    }
    let lhs = trim_ascii_ws(text_of(db, db.nodes[stmt_id].span));
    guard lhs == var_name else { return false; }
    let op = db.nodes[stmt_id].op_tok;
    if op == TOK_INC { return true; }
    let rhs = db.nodes[stmt_id].first;
    if op == TOK_PLUSEQ { return is_unit_int_lit_node(db, rhs); }
    if op == TOK_ASSIGN && rhs >= 0 && db.nodes[rhs].kind == AstKind.BinaryExpr && db.nodes[rhs].op_tok == TOK_PLUS {
        let l = db.nodes[rhs].first;
        let r = if l >= 0 { db.nodes[l].next } else { -1 };
        return l >= 0 && db.nodes[l].kind == AstKind.Ident && trim_ascii_ws(text_of(db, db.nodes[l].span)) == var_name
            && is_unit_int_lit_node(db, r);
    }
    return false;
}

recursive fn subtree_mutates_name(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if db.nodes[node_id].kind == AstKind.AssignStmt {
        if trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == name {
            return true;
        }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_mutates_name(db, child, name) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

recursive fn expr_reads_mutated(db: const CompilerDb&, expr_id: i32, body_id: i32) -> bool {
    guard expr_id >= 0 && expr_id < db.nodes.len else { return false; }
    if db.nodes[expr_id].kind == AstKind.Ident {
        return subtree_mutates_name(db, body_id, trim_ascii_ws(text_of(db, db.nodes[expr_id].span)));
    }
    if db.nodes[expr_id].kind == AstKind.CallExpr || db.nodes[expr_id].kind == AstKind.UfcsCallExpr {
        return true;
    }
    var child = db.nodes[expr_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if expr_reads_mutated(db, child, body_id) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

recursive fn body_advances_var(db: const CompilerDb&, node_id: i32, var_name: const u8[:]) -> bool, bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false, true; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.WhileStmt || k == AstKind.ForStmt || k == AstKind.LoopStmt { return false, true; }
    if k == AstKind.AssignStmt {
        if trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == var_name {
            if is_step_one_inc_of(db, node_id, var_name) { return true, true; }
            return false, false;
        }
        return false, true;
    }
    if k == AstKind.ReturnStmt || k == AstKind.BreakStmt { return true, true; }
    if k == AstKind.IfStmt {
        let cond_n = db.nodes[node_id].first;
        let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
        let ta, tok = body_advances_var(db, then_n, var_name);
        if !tok { return false, false; }
        if else_n < 0 { return false, true; }
        let ea, eok = body_advances_var(db, else_n, var_name);
        return ta && ea, eok;
    }
    if k == AstKind.Block { return stmts_advance_var(db, db.nodes[node_id].first, var_name, false); }
    return false, true;
}

// The statements from `first` to the end of their block, as
// body_advances_var; `did_inc`: the counter stepped before them.
recursive fn stmts_advance_var(db: const CompilerDb&, first: i32, var_name: const u8[:], did_inc_in: bool) -> bool, bool {
    var did_inc = did_inc_in;
    var cur = first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.ContinueStmt && !did_inc { return false, false; }
        if db.nodes[cur].kind == AstKind.GuardStmt {
            let ga, gok, ends = guard_advances_var(db, cur, var_name, did_inc);
            if ends { return ga, gok; }
        } else {
            let ca, cok = body_advances_var(db, cur, var_name);
            if !cok { return false, false; }
            if ca { did_inc = true; }
        }
        cur = db.nodes[cur].next;
    }
    return did_inc, true;
}

// A guard among a loop body's statements (stmts_advance_var). Its else
// runs as a branch does. One that skips the rest of the block
// (guard_skips_rest) ends it (`ends`): the counter steps on every path
// where both the rest and the else step it, or it stepped before.
recursive fn guard_advances_var(db: const CompilerDb&, node_id: i32, var_name: const u8[:], did_inc: bool) -> bool, bool, bool {
    let cond_n = db.nodes[node_id].first;
    let else_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    var ea = did_inc;
    if else_n >= 0 {
        let a, ok = stmts_advance_var(db, db.nodes[else_n].first, var_name, did_inc);
        if !ok { return false, false, true; }
        ea = a;
    }
    if !guard_skips_rest(db, node_id) { return did_inc, true, false; }
    let ra, rok = stmts_advance_var(db, db.nodes[node_id].next, var_name, did_inc);
    return ra && ea, rok, true;
}

fn match_bounded_while(db: const CompilerDb&, st: const AnalysisState&, cond_n: i32, body_n: i32) -> i32, i32, bool, bool {
    guard cond_n >= 0 && db.nodes[cond_n].kind == AstKind.BinaryExpr else { return -1, -1, false, false; }
    let op = db.nodes[cond_n].op_tok;
    guard op == TOK_LT || op == TOK_LE else { return -1, -1, false, false; }
    let lhs = db.nodes[cond_n].first;
    let hi_n = if lhs >= 0 { db.nodes[lhs].next } else { -1 };
    guard lhs >= 0 && hi_n >= 0 else { return -1, -1, false, false; }
    var var_n = lhs;
    if db.nodes[lhs].kind == AstKind.BinaryExpr && db.nodes[lhs].op_tok == TOK_PLUS {
        var_n = db.nodes[lhs].first;
    }
    guard var_n >= 0 && db.nodes[var_n].kind == AstKind.Ident else { return -1, -1, false, false; }
    guard db.nodes[var_n].ty_kind == TyKind.I64 else { return -1, -1, false, false; }
    guard !expr_reads_mutated(db, hi_n, body_n) else { return -1, -1, false, false; }
    // Goose reads the bound in each iteration (goose_spec.md §6.4), where
    // the range reads it once: no bound the body writes, through a field,
    // an element, a buffer method or a mutable reference argument either,
    // nor a variable the body writes other than by its steps.
    guard !operand_read_before_write(db, st, hi_n, body_n, false) else { return -1, -1, false, false; }
    let vname = trim_ascii_ws(text_of(db, db.nodes[var_n].span));
    guard !subtree_writes_root(db, st, body_n, vname, WRITES_NO_ASSIGN) else { return -1, -1, false, false; }
    let adv, ok = body_advances_var(db, body_n, vname);
    guard adv && ok else { return -1, -1, false, false; }
    return var_n, hi_n, op == TOK_LE, true;
}

fn write_while_stmt(
    db:     const CompilerDb&,
    st:     const AnalysisState&,
    ec:     EmitCtx&,
    cond_n: i32,
    body_n: i32,
    depth:  i32,
    out:    u8[>..]&,
) {
    if st.bounded_loops {
        let var_n, hi_n, is_le, ok_b = match_bounded_while(db, st, cond_n, body_n);
        if ok_b {
            {
                var vb: u8[>..]  = [];
                var hb: u8[>..]  = [];
                var kn: u8[..64] = [];
                write_tmp_name(ec, kn);
                emit_i64_bound(db, st, ec, var_n, depth, out, vb);
                emit_i64_bound(db, st, ec, hi_n, depth, out, hb);
                write_indent(out, depth);
                out.append("for ");
                out.append(kn[..]);
                if is_le {
                    out.append(" in [0 : (if (");
                    out.append(vb[..]);
                    out.append(") <= (");
                    out.append(hb[..]);
                    out.append(") then Hiss.rangeCount (");
                    out.append(vb[..]);
                    out.append(") (");
                    out.append(hb[..]);
                    out.append(") + 1 else 0)] do\n");
                } else {
                    out.append(" in [0 : Hiss.rangeCount (");
                    out.append(vb[..]);
                    out.append(") (");
                    out.append(hb[..]);
                    out.append(")] do\n");
                }
            }
            {
                var cv: u8[>..] = [];
                emit_cond_val(db, st, ec, cond_n, add_i32(depth, 1), out, cv);
                write_indent(out, add_i32(depth, 1));
                out.append("if !(");
                out.append(cv[..]);
                out.append(") then\n");
                write_indent(out, add_i32(depth, 2));
                out.append("break\n");
            }
            ec.loop_defer_marks.push(ec.defer_nodes.len as i32);
            write_block_stmts(db, st, ec, body_n, add_i32(depth, 1), out, false);
            let _ = ec.loop_defer_marks.pop();
            return;
        }
    }
    if needs_sc_lower(db, st, cond_n) || node_may_abort(db, st, cond_n) {
        write_indent(out, depth);
        out.append("repeat\n");
        {
            var cv: u8[>..] = [];
            lower_expr_to_val(db, st, ec, cond_n, add_i32(depth, 1), out, cv);
            write_indent(out, add_i32(depth, 1));
            out.append("if !(");
            out.append(cv[..]);
            out.append(") then\n");
            write_indent(out, add_i32(depth, 2));
            out.append("break\n");
        }
        ec.loop_defer_marks.push(ec.defer_nodes.len as i32);
        write_block_stmts(db, st, ec, body_n, add_i32(depth, 1), out, false);
        let _ = ec.loop_defer_marks.pop();
        return;
    }
    write_indent(out, depth);
    out.append("while ");
    write_inline_expr(db, st, cond_n, out, false);
    out.append(" do\n");
    ec.loop_defer_marks.push(ec.defer_nodes.len as i32);
    write_block_stmts(db, st, ec, body_n, add_i32(depth, 1), out, false);
    let _ = ec.loop_defer_marks.pop();
}

recursive fn write_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    in_tail: bool = false,
) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.LetDecl { write_let_stmt(db, st, ec, node_id, depth, out); return; }
    if k == AstKind.AssignStmt { write_assign_stmt(db, st, ec, node_id, depth, out); return; }
    if k == AstKind.ReturnStmt { write_return_stmt(db, st, ec, node_id, depth, out); return; }
    if k == AstKind.IfStmt { write_if_stmt(db, st, ec, node_id, depth, out, in_tail); return; }
    if k == AstKind.MatchStmt { write_match_stmt(db, st, ec, node_id, depth, out, in_tail); return; }
    if k == AstKind.ForStmt { write_for_stmt(db, st, ec, node_id, depth, out); return; }
    if k == AstKind.ConstAssert { return; }
    if k == AstKind.GuardStmt {
        // One whose else leaves, or that ends its block: `if !(c) then s`.
        // A guard that skips the rest of its block is written with that
        // rest (write_guard_rest).
        let cond_n = db.nodes[node_id].first;
        let else_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        {
            var cv: u8[>..] = [];
            emit_cond_val(db, st, ec, cond_n, depth, out, cv);
            write_indent(out, depth);
            out.append("if !(");
            out.append(cv[..]);
            out.append(") then\n");
        }
        write_block_stmts(db, st, ec, else_n, add_i32(depth, 1), out, false);
        return;
    }
    if k == AstKind.WhileStmt {
        let cond_n = db.nodes[node_id].first;
        let body_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        write_while_stmt(db, st, ec, cond_n, body_n, depth, out);
        return;
    }
    if k == AstKind.LoopStmt {
        write_indent(out, depth);
        out.append("repeat\n");
        ec.loop_defer_marks.push(ec.defer_nodes.len as i32);
        write_block_stmts(db, st, ec, db.nodes[node_id].first, add_i32(depth, 1), out, false);
        let _ = ec.loop_defer_marks.pop();
        return;
    }
    if k == AstKind.BlockExpr {
        write_block_stmts(db, st, ec, db.nodes[node_id].first, depth, out, in_tail);
        return;
    }
    if k == AstKind.DeferStmt {
        ec.defer_nodes.push(db.nodes[node_id].first);
        return;
    }
    if k == AstKind.BreakStmt {
        emit_loop_exit_writeback(db, st, ec, depth, out);
        if ec.loop_defer_marks.len > 0 {
            let lmark = ec.loop_defer_marks[dec_i64(ec.loop_defer_marks.len)] as i64;
            emit_defers_down_to(db, st, ec, lmark, depth, out);
        }
        write_indent(out, depth);
        out.append("break\n");
        return;
    }
    if k == AstKind.ContinueStmt {
        emit_loop_exit_writeback(db, st, ec, depth, out);
        if ec.loop_defer_marks.len > 0 {
            let lmark = ec.loop_defer_marks[dec_i64(ec.loop_defer_marks.len)] as i64;
            emit_defers_down_to(db, st, ec, lmark, depth, out);
        }
        write_indent(out, depth);
        out.append("continue\n");
        return;
    }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        if in_tail && !ec.ret_is_void {
            emit_tail_return_expr(db, st, ec, node_id, depth, out);
            return;
        }
        write_call_stmt(db, st, ec, node_id, depth, out);
        return;
    }
    if in_tail && !ec.ret_is_void && is_expr_like_node(db, node_id) {
        emit_tail_return_expr(db, st, ec, node_id, depth, out);
    }
}

// Whether a block's last statement leaves it, so that its end is not
// reached: `return`, `break`, `continue`, a `loop` no `break` leaves
// (loop_falls).
fn stmt_is_exit(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.LoopStmt { return !loop_falls(db, node_id); }
    return k == AstKind.ReturnStmt || k == AstKind.BreakStmt || k == AstKind.ContinueStmt;
}

// wb_end: a `for &x` body, the write-back entry to run when control falls
// off its end, before the block's defers (-1: none).
recursive fn write_block_stmts(
    db:       const CompilerDb&,
    st:       const AnalysisState&,
    ec:       EmitCtx&,
    block_id: i32,
    depth:    i32,
    out:      u8[>..]&,
    in_tail:  bool = false,
    wb_end:   i64  = -1,
) {
    let first = if block_id >= 0 && block_id < db.nodes.len { db.nodes[block_id].first } else { -1 };
    if first < 0 {
        write_indent(out, depth);
        out.append("pure ()\n");
        return;
    }
    write_stmt_block(db, st, ec, first, depth, out, in_tail, wb_end);
}

// The statements from `first` to the end of their block, as a block: the
// defers declared among them run at its end, after the write-back wb_end.
recursive fn write_stmt_block(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    first:   i32,
    depth:   i32,
    out:     u8[>..]&,
    in_tail: bool,
    wb_end:  i64,
) {
    let mark = ec.defer_nodes.len as i32;
    ec.defer_marks.push(mark);
    let last_st, ended = write_stmts_from(db, st, ec, first, depth, out, in_tail, wb_end);
    let _ = ec.defer_marks.pop();
    if !ended && wb_end >= 0 && wb_end < ec.wb_nodes.len && !stmt_is_exit(db, last_st) {
        emit_for_ref_writeback(db, st, ec, wb_end, depth, out);
    }
    let emit_tail_defers = !ec.in_defer && !stmt_is_exit(db, last_st) && !(in_tail && !ec.ret_is_void);
    if emit_tail_defers {
        emit_defers_down_to(db, st, ec, mark, depth, out);
    }
    if ec.defer_nodes.len > mark {
        ec.defer_nodes.resize(mark);
    }
}

// Writes the statements from `first` to the end of their block, and gives
// the last one written at this level. A guard that skips the rest of the
// block (guard_skips_rest) is written as the `if` it is, the rest inside
// it (write_guard_rest): it ends the block (`ended`), and its branches
// write the write-back wb_end.
recursive fn write_stmts_from(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    first:   i32,
    depth:   i32,
    out:     u8[>..]&,
    in_tail: bool,
    wb_end:  i64,
) -> i32, bool {
    var cur = first;
    var last_st: i32 = -1;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if guard_skips_rest(db, cur) {
            write_guard_rest(db, st, ec, cur, depth, out, in_tail, wb_end);
            return cur, true;
        }
        write_stmt(db, st, ec, cur, depth, out, in_tail && db.nodes[cur].next < 0);
        last_st = cur;
        cur = db.nodes[cur].next;
    }
    return last_st, false;
}

// `guard c; rest` as `if c then rest`, and `guard c else { s } rest`,
// where `s` may reach its end, as `if c then rest else s` (goose_spec.md
// §6.4): the rest of the block runs only where `c` holds. The rest is a
// block of its own, for the defers declared in it. Each branch ends as
// the block does, with the write-back wb_end, and is `pure ()` where
// nothing else is written in it.
recursive fn write_guard_rest(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
    in_tail: bool,
    wb_end:  i64,
) {
    let cond_n = db.nodes[node_id].first;
    let else_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    let has_else = else_n >= 0 && db.nodes[else_n].first >= 0;
    {
        var cv: u8[>..] = [];
        emit_cond_val(db, st, ec, cond_n, depth, out, cv);
        write_indent(out, depth);
        out.append("if ");
        out.append(cv[..]);
        out.append(" then\n");
    }
    let inner = add_i32(depth, 1);
    var start = out.len;
    write_stmt_block(db, st, ec, db.nodes[node_id].next, inner, out, in_tail, wb_end);
    write_pure_if_empty(out, start, inner);
    guard has_else || (wb_end >= 0 && wb_end < ec.wb_nodes.len) else { return; }
    write_indent(out, depth);
    out.append("else\n");
    start = out.len;
    if has_else {
        write_stmt_block(db, st, ec, db.nodes[else_n].first, inner, out, in_tail, wb_end);
    } else {
        emit_for_ref_writeback(db, st, ec, wb_end, inner, out);
    }
    write_pure_if_empty(out, start, inner);
}

// `pure ()` for a branch that nothing was written into since `start`.
fn write_pure_if_empty(out: u8[>..]&, start: i64, depth: i32) {
    guard out.len == start else { return; }
    write_indent(out, depth);
    out.append("pure ()\n");
}

fn write_ret_tuple_type(
    db:   const CompilerDb&,
    st:   const AnalysisState&,
    plan: const FnPlan,
    out:  u8[>..]&,
) -> i32 {
    var total: i32 = 0;
    if !plan.ret_is_void {
        let aux_sp = db.nodes[plan.fn_node].aux_span;
        let raw = trim_ascii_ws(text_of(db, aux_sp));
        var rest = raw;
        for step in inc_i64(raw.len) {
            let part, tail, has_comma = split_at_str(rest, ",");
            if total > 0 { out.append(" × "); }
            write_lean_type_sym(db, st, aux_sp.file_id, part, out);
            total = inc_i32(total);
            if !has_comma { break; }
            rest = tail;
        }
    }
    var child = db.nodes[plan.fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            let p_sp = db.nodes[child].aux_span;
            let raw_t = text_of(db, p_sp);
            let td = parse_type_desc(db, raw_t, p_sp.file_id);
            if is_mut_ref_param(td) {
                if total > 0 { out.append(" × "); }
                write_lean_type_sym(db, st, p_sp.file_id, raw_t, out);
                total = inc_i32(total);
            }
        }
        child = db.nodes[child].next;
    }
    if total == 0 { out.append("Unit"); }
    return total;
}

// Whether a function's last statement never reaches its end, for the
// `return default` Lean's `do` needs after it: a `loop`, or `while true`,
// that no `break` leaves (loop_falls), or an `if` whose branches end so.
recursive fn stmt_always_diverges(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.LoopStmt { return !loop_falls(db, node_id); }
    if k == AstKind.WhileStmt {
        let c = db.nodes[node_id].first;
        return c >= 0 && db.nodes[c].kind == AstKind.BoolLit && db.nodes[c].const_val != 0 && !loop_falls(db, node_id);
    }
    if k == AstKind.IfStmt {
        let c = db.nodes[node_id].first;
        let t = if c >= 0 { db.nodes[c].next } else { -1 };
        let e = if t >= 0 { db.nodes[t].next } else { -1 };
        if t < 0 || e < 0 { return false; }
        let tl = if db.nodes[t].kind == AstKind.Block { db.nodes[t].last } else { t };
        let el = if db.nodes[e].kind == AstKind.Block { db.nodes[e].last } else { e };
        return stmt_always_diverges(db, tl) && stmt_always_diverges(db, el);
    }
    return false;
}

// `let mut p := p` for each parameter the body rebinds: a mutable reference
// (written back to the caller through the result), a `var` parameter, and
// one the body writes otherwise (an array passed by value to a mutable
// slice parameter, say), which are copies of the caller's value; not one
// the body declares again, a shadow Lean refuses for a `let mut`.
fn write_param_rebinds(db: const CompilerDb&, ec: const EmitCtx&, plan: const FnPlan, depth: i32, out: u8[>..]&) {
    for i in ec_mr_count(ec) {
        let mn = ec_mr_at(ec, i);
        write_indent(out, depth);
        out.append("let mut ");
        write_lean_ident(out, mn);
        out.append(" := ");
        write_lean_ident(out, mn);
        out.append("\n");
    }
    var child = db.nodes[plan.fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            let pname = trim_ascii_ws(text_of(db, db.nodes[child].span));
            let p_sp = db.nodes[child].aux_span;
            let is_var = (db.nodes[child].extra_flags & PARAM_FLAG_VAR) != 0;
            let rebind = (is_var || str_in_list(ec.written, pname)) && !subtree_declares_name(db, plan.body_node, pname);
            if rebind && !is_mut_ref_param(parse_type_desc(db, text_of(db, p_sp), p_sp.file_id)) {
                write_indent(out, depth);
                out.append("let mut ");
                write_lean_ident(out, pname);
                out.append(" := ");
                write_lean_ident(out, pname);
                out.append("\n");
            }
        }
        child = db.nodes[child].next;
    }
}

// Text for a doc comment: one line, and no `-/` or `/-`, which would end or
// nest the comment.
fn write_doc_text(out: u8[>..]&, s: const u8[:]) {
    for b in s {
        let prev: u8 = if out.len > 0 { out[dec_i64(out.len)] } else { ' ' };
        if (b == '/' && prev == '-') || (b == '-' && prev == '/') { out.push(' '); }
        out.push(if b == '\n' || b == '\r' { ' ' } else { b });
    }
}

// Text inside a Lean string literal.
fn write_lean_str_text(out: u8[>..]&, s: const u8[:]) {
    for b in s {
        if b == '"' || b == '\\' { out.push('\\'); }
        out.push(if b == '\n' || b == '\r' { ' ' } else { b });
    }
}

// The Goose name of an extern fn, with its namespace: `cpu_detail::clmul`.
fn write_extern_goose_name(db: const CompilerDb&, plan: const FnPlan, out: u8[>..]&) {
    let ns = effective_fn_ns(db, plan.fn_node, plan.file_id);
    if ns.len > 0 {
        out.append(ns);
        out.append("::");
    }
    out.append(strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[plan.fn_node].span))));
}

fn write_extern_doc(db: const CompilerDb&, plan: const FnPlan, is_pure: bool, out: u8[>..]&) {
    var name: u8[>..] = [];
    write_extern_goose_name(db, plan, name);
    out.append(if is_pure { "/-- Goose `extern pure fn " } else { "/-- Goose `extern fn " });
    write_doc_text(out, name[..]);
    out.append("`, C symbol `");
    write_doc_text(out, extern_c_symbol(db, plan.fn_node));
    out.append(if is_pure {
        "`: opaque, a function of its arguments that has no Lean implementation. -/\n"
    } else {
        "`: opaque, an IO action (C may have effects, abort or crash) that has no Lean implementation. -/\n"
    });
}

// What an extern fn with effects does when evaluated: throws an IO error
// that names it (`@[implemented_by]` of its opaque declaration), whatever
// its `argc` arguments.
fn write_extern_unavailable(db: const CompilerDb&, plan: const FnPlan, ident: const u8[:], sig: const u8[:], argc: i32, out: u8[>..]&) {
    out.append("private def ");
    out.append(ident);
    out.append(".unavailable : ");
    out.append(sig);
    out.append(" :=\n  ");
    for i in argc {
        out.append(if i == 0 { "fun _" } else { " _" });
    }
    if argc > 0 { out.append(" => "); }
    out.append("throw (IO.userError \"hiss: extern fn ");
    var name: u8[>..] = [];
    write_extern_goose_name(db, plan, name);
    write_lean_str_text(out, name[..]);
    out.append(" (C symbol ");
    write_lean_str_text(out, extern_c_symbol(db, plan.fn_node));
    out.append(") has no Lean implementation\")\n");
}

// An extern fn (goose_spec.md §7.10), declared opaque: a constant of its
// type with its value hidden, so a proof can use the type and nothing
// else, and Lean takes no axiom for it. Mutable parameters are results, as
// for any function: C may write through them. The type is written with
// arrows, without binders, which a parameter named as a type it uses
// (`tree: tree&`) would shadow. `extern pure fn` is a function of its
// arguments, noncomputable: Lean has no code for it, so what evaluates it
// is refused when compiled (emit_lean_module opens a `noncomputable
// section`, which marks its callers) instead of running with a default.
// Any other extern may have effects and is an IO action, which throws
// when evaluated.
fn write_extern_decl(db: const CompilerDb&, st: const AnalysisState&, plan: const FnPlan, out: u8[>..]&) -> bool {
    var ident: u8[>..] = [];
    let ns_col = fn_has_emitted_ns_collision(db, st, plan.fn_sym);
    write_mangled_fn_ident(db, plan.fn_node, plan.fn_sym, plan.mangle_arity, plan.mangle_types, ns_col, ident);
    var sig:  u8[>..] = [];
    var argc: i32     = 0;
    var child = db.nodes[plan.fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            let p_sp = db.nodes[child].aux_span;
            write_lean_type_sym(db, st, p_sp.file_id, text_of(db, p_sp), sig);
            sig.append(" → ");
            argc = inc_i32(argc);
        }
        child = db.nodes[child].next;
    }
    var ret: u8[>..] = [];
    let total = write_ret_tuple_type(db, st, plan, ret);
    let is_pure = is_pure_extern_fn(db, plan.fn_node);
    let paren = !is_pure && (total > 1 || slice_find(ret[..], " ") >= 0);
    sig.append(if is_pure { "" } else if paren { "IO (" } else { "IO " });
    sig.append(ret[..]);
    if paren { sig.append(")"); }
    if !is_pure { write_extern_unavailable(db, plan, ident[..], sig[..], argc, out); }
    write_extern_doc(db, plan, is_pure, out);
    if is_pure {
        out.append("noncomputable opaque ");
    } else {
        out.append("@[implemented_by ");
        out.append(ident[..]);
        out.append(".unavailable] opaque ");
    }
    out.append(ident[..]);
    out.append(" : ");
    out.append(sig[..]);
    out.append("\n");
    return true;
}

fn write_fn_def(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    plan:    const FnPlan,
    out:     u8[>..]&,
    err_out: u8[>..]&,
) -> bool {
    if is_extern_fn(db, plan.fn_node) { return write_extern_decl(db, st, plan, out); }
    var written:  u8[..64][>..] = [];
    var wb_nodes: i32[>..]      = [];
    var wb_loops: i32[>..]      = [];
    var wb_buf:   u8[>..]       = [];
    var wb_offs:  i32[>..]      = [];
    var wb_lens:  i32[>..]      = [];
    collect_written_names(db, st, plan.body_node, written);
    var mr_buf:           u8[>..]  = [];
    var mr_offs:          i32[>..] = [];
    var mr_lens:          i32[>..] = [];
    var defer_nodes:      i32[>..] = [];
    var defer_marks:      i32[>..] = [];
    var loop_defer_marks: i32[>..] = [];
    let use_io = st.allow_io && plan.uses_io;
    var ec = EmitCtx {
        tmp_counter:      0,
        ret_is_void:      plan.ret_is_void,
        ret_count:        plan.ret_count,
        mut_ref_count:    plan.mut_ref_count,
        mr_buf:           mr_buf,
        mr_offs:          mr_offs,
        mr_lens:          mr_lens,
        in_abort_fn:      plan.may_abort,
        defer_nodes:      defer_nodes,
        defer_marks:      defer_marks,
        loop_defer_marks: loop_defer_marks,
        in_io_fn:         use_io,
        fn_node:          plan.fn_node,
        written:          written,
        wb_nodes:         wb_nodes,
        wb_loops:         wb_loops,
        wb_buf:           wb_buf,
        wb_offs:          wb_offs,
        wb_lens:          wb_lens,
    };
    let is_rec = plan.is_recursive
        || (db.nodes[plan.fn_node].mod_flags & FN_MOD_RECURSIVE) != 0
        || (db.nodes[plan.fn_node].flags & FN_FLAG_RECURSIVE) != 0;
    out.append(if is_rec { "partial def " } else { "def " });
    let ns_col = fn_has_emitted_ns_collision(db, st, plan.fn_sym);
    write_mangled_fn_ident(db, plan.fn_node, plan.fn_sym, plan.mangle_arity, plan.mangle_types, ns_col, out);
    var child = db.nodes[plan.fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            let pname = trim_ascii_ws(text_of(db, db.nodes[child].span));
            let p_sp = db.nodes[child].aux_span;
            let raw_t = text_of(db, p_sp);
            let td = parse_type_desc(db, raw_t, p_sp.file_id);
            if is_mut_ref_param(td) { ec_push_mr(ec, pname); }
            out.append(" (");
            write_lean_ident(out, pname);
            out.append(" : ");
            write_lean_type_sym(db, st, p_sp.file_id, raw_t, out);
            out.append(")");
        }
        child = db.nodes[child].next;
    }
    out.append(" : ");
    let total_outs = add_i32(plan.ret_count, plan.mut_ref_count);
    var ret_buf: u8[>..] = [];
    write_ret_tuple_type(db, st, plan, ret_buf);
    let mr_n = ec_mr_count(ec);
    if use_io {
        let need_paren = total_outs > 1 || slice_find(ret_buf[..], " ") >= 0;
        out.append("IO ");
        if need_paren { out.append("("); }
        out.append(ret_buf[..]);
        if need_paren { out.append(")"); }
        out.append(" := do\n");
        let base_depth: i32 = if plan.may_abort { 2 } else { 1 };
        if plan.may_abort {
            out.append("  let _ioRes ← (show ExceptT Abort IO ");
            if need_paren { out.append("("); }
            out.append(ret_buf[..]);
            if need_paren { out.append(")"); }
            out.append(" from do\n");
        }
        write_param_rebinds(db, ec, plan, base_depth, out);
        if plan.ret_is_void {
            if plan.body_node >= 0 && db.nodes[plan.body_node].first >= 0 {
                write_block_stmts(db, st, ec, plan.body_node, base_depth, out, false);
            }
            emit_defers_down_to(db, st, ec, 0, base_depth, out);
            write_indent(out, base_depth);
            if mr_n == 0 {
                out.append("pure ()\n");
            } else if mr_n == 1 {
                out.append("return ");
                write_lean_ident(out, ec_mr_at(ec, 0));
                out.append("\n");
            } else {
                out.append("return (");
                for i in mr_n {
                    if i > 0 { out.append(", "); }
                    write_lean_ident(out, ec_mr_at(ec, i));
                }
                out.append(")\n");
            }
        } else {
            write_block_stmts(db, st, ec, plan.body_node, base_depth, out, true);
            if plan.body_node >= 0 && plan.body_node < db.nodes.len {
                if stmt_always_diverges(db, db.nodes[plan.body_node].last) {
                    write_indent(out, base_depth);
                    out.append("return default\n");
                }
            }
        }
        if plan.may_abort {
            out.append("  ).run\n");
            out.append("  match _ioRes with\n");
            out.append("  | .ok _v => pure _v\n");
            out.append("  | .error _e => throw (IO.userError (reprStr _e))\n");
        }
        if ec.has_err {
            err_out.clear();
            err_out.append(ec.err_msg[..]);
            return false;
        }
        if ec.buf_overflow {
            err_out.clear();
            err_out.append("expression exceeds lowering buffer");
            return false;
        }
        return true;
    }
    if plan.may_abort {
        out.append("Res ");
        let need_paren = total_outs > 1 || slice_find(ret_buf[..], " ") >= 0;
        if need_paren { out.append("("); }
        out.append(ret_buf[..]);
        if need_paren { out.append(")"); }
        out.append(" := do\n");
    } else {
        out.append(ret_buf[..]);
        out.append(" := Id.run do\n");
    }
    write_param_rebinds(db, ec, plan, 1, out);
    if plan.ret_is_void {
        if plan.body_node >= 0 && db.nodes[plan.body_node].first >= 0 {
            write_block_stmts(db, st, ec, plan.body_node, 1, out, false);
        }
        emit_defers_down_to(db, st, ec, 0, 1, out);
        if mr_n == 0 {
            out.append("  pure ()\n");
        } else if mr_n == 1 {
            out.append("  return ");
            write_lean_ident(out, ec_mr_at(ec, 0));
            out.append("\n");
        } else {
            out.append("  return (");
            for i in mr_n {
                if i > 0 { out.append(", "); }
                write_lean_ident(out, ec_mr_at(ec, i));
            }
            out.append(")\n");
        }
    } else {
        write_block_stmts(db, st, ec, plan.body_node, 1, out, true);
        if plan.body_node >= 0 && plan.body_node < db.nodes.len {
            let last_st = db.nodes[plan.body_node].last;
            if stmt_always_diverges(db, last_st) {
                out.append("  -- unreachable: Goose loop never falls through\n");
                out.append("  return default\n");
            }
        }
    }
    if ec.has_err {
        err_out.clear();
        err_out.append(ec.err_msg[..]);
        return false;
    }
    if ec.buf_overflow {
        err_out.clear();
        err_out.append("expression exceeds lowering buffer");
        return false;
    }
    return true;
}

fn type_str_has_float(raw: const u8[:]) -> bool {
    let t, _ = strip_ty_quals(raw);
    return t == "f32" || t == "f64" || slice_find(t, "f32") >= 0 || slice_find(t, "f64") >= 0;
}

// Whether a struct or enum holds a float, in a field or a payload, also
// through a type alias or the structs and enums it holds: Lean derives no
// DecidableEq for one (`struct C4 { re: D4 }` with `D4`'s fields f64).
recursive fn decl_has_float(db: const CompilerDb&, node_id: i32, depth: i32 = 0) -> bool {
    guard depth < 16 else { return false; }
    var f = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        let fsp = db.nodes[f].aux_span;
        if type_str_has_float(text_of(db, fsp)) { return true; }
        if db.nodes[f].kind == AstKind.FieldDecl && fsp.len > 0 {
            let td = parse_type_desc(db, text_of(db, fsp), fsp.file_id);
            if is_float_ty(td.kind) || is_float_ty(td.elem_kind) { return true; }
            let named = td.kind == TyKind.Struct || td.kind == TyKind.Enum || td.elem_kind == TyKind.Struct || td.elem_kind == TyKind.Enum;
            let dn = if named && td.sym_id >= 0 && td.sym_id < db.symbols.len { db.symbols[td.sym_id].decl_node } else { -1 };
            if dn >= 0 && dn < db.nodes.len && dn != node_id && decl_has_float(db, dn, inc_i32(depth)) { return true; }
        }
        if decl_has_float(db, f, inc_i32(depth)) { return true; }
        f = db.nodes[f].next;
    }
    return false;
}

fn write_type_decl(
    db:     const CompilerDb&,
    st:     const AnalysisState&,
    all_ty: const i32[:],
    sym_id: i32,
    out:    u8[>..]&,
) {
    guard sym_id >= 0 && sym_id < db.symbols.len else { return; }
    let sym = db.symbols[sym_id];
    let node_id = sym.decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    // A type alias, for proofs to name (goose_spec.md §3.2); hiss's own
    // output writes the type it names instead.
    if sym.kind == SymKind.TypeAliasSym {
        out.append("abbrev ");
        write_lean_sym_ident(db, sym_id, sym_has_emitted_ns_collision(db, st, sym_id), out);
        out.append(" := ");
        write_lean_type_sym(db, st, sym.type_span.file_id, text_of(db, sym.type_span), out);
        out.append("\n\n");
        return;
    }
    let has_flt = decl_has_float(db, node_id);
    if sym.kind == SymKind.EnumSym {
        out.append("inductive ");
        write_lean_sym_ident(db, sym_id, sym_has_emitted_ns_collision(db, st, sym_id), out);
        out.append(" where\n");
        var v = db.nodes[node_id].first;
        for step in db.nodes.len {
            guard v >= 0 && v < db.nodes.len else { break; }
            out.append("  | ");
            write_lean_member_ident(out, text_of(db, db.nodes[v].span));
            var pf = db.nodes[v].first;
            if pf >= 0 {
                for pstep in db.nodes.len {
                    guard pf >= 0 && pf < db.nodes.len else { break; }
                    if db.nodes[pf].kind == AstKind.FieldDecl {
                        out.append(" (");
                        write_lean_ident(out, text_of(db, db.nodes[pf].span));
                        out.append(" : ");
                        let fsp = db.nodes[pf].aux_span;
                        write_lean_type_sym(db, st, fsp.file_id, text_of(db, fsp), out);
                        out.append(")");
                    }
                    pf = db.nodes[pf].next;
                }
            } else {
                let psp = db.nodes[v].aux_span;
                let pty = trim_ascii_ws(text_of(db, psp));
                if pty.len > 0 {
                    out.append(" (val : ");
                    write_lean_type_sym(db, st, psp.file_id, pty, out);
                    out.append(")");
                }
            }
            out.append("\n");
            v = db.nodes[v].next;
        }
        out.append(if has_flt { "  deriving BEq, Repr, Inhabited\n\n" } else { "  deriving DecidableEq, Repr, Inhabited\n\n" });
        return;
    }
    if sym.kind == SymKind.StructSym {
        out.append("structure ");
        write_lean_sym_ident(db, sym_id, sym_has_emitted_ns_collision(db, st, sym_id), out);
        out.append(" where\n");
        var f = db.nodes[node_id].first;
        for step in db.nodes.len {
            guard f >= 0 && f < db.nodes.len else { break; }
            // Pad bytes are never read and `==` ignores them (goose_spec.md §3.2).
            if db.nodes[f].kind == AstKind.FieldDecl && (db.nodes[f].extra_flags & PARAM_FLAG_PAD_FIELD) == 0 {
                out.append("  ");
                write_lean_member_ident(out, text_of(db, db.nodes[f].span));
                out.append(" : ");
                let fsp = db.nodes[f].aux_span;
                write_lean_type_sym(db, st, fsp.file_id, text_of(db, fsp), out);
                // A default hiss cannot write here is left to the literals,
                // which skip their function if they leave its field out.
                let def_n = db.nodes[f].first;
                if def_n >= 0 && default_in_structure(db, def_n, 0) {
                    out.append(" := ");
                    write_inline_expr(db, st, def_n, out, false);
                }
                out.append("\n");
            }
            f = db.nodes[f].next;
        }
        out.append(if has_flt { "  deriving BEq, Repr, Inhabited\n\n" } else { "  deriving DecidableEq, Repr, Inhabited\n\n" });
    }
}

// The type of a constant without a written one: its initializer's
// (const_value_desc). A named constant (an integer constant expression) is
// an Int64, or a UInt64 where a literal above i64.max decides it, not by its
// value's bits: -3 and 1 << 63 are i64 constants (goose_spec.md §3.1). False
// for a type hiss does not write, which classify_consts leaves out.
fn write_untyped_const_type(db: const CompilerDb&, st: const AnalysisState&, sym: i32, rhs: i32, out: u8[>..]&) -> bool {
    let td = const_value_desc(db, sym);
    if td.kind == TyKind.IntLit {
        out.append(if int_const_is_u64(db, rhs) { "UInt64" } else { "Int64" });
        return true;
    }
    if is_scalar_ty_kind(td.kind) {
        out.append(lean_ty_kind_name(td.kind));
        return true;
    }
    if td.kind == TyKind.ByteSlice && td.array_kind == ArrayKind.Slice {
        out.append("Array UInt8");
        return true;
    }
    guard (td.kind == TyKind.Struct || td.kind == TyKind.Enum) && td.sym_id >= 0 && td.sym_id < db.symbols.len else { return false; }
    write_lean_sym_ident(db, td.sym_id, sym_has_emitted_ns_collision(db, st, td.sym_id), out);
    return true;
}

// The type of an array constant without a written one: an array of the
// element type the sema gave its literal (goose_spec.md §4.2).
fn write_own_array_lean_type(db: const CompilerDb&, st: const AnalysisState&, rhs: i32, out: u8[>..]&) {
    let ek = db.nodes[rhs].elem_ty;
    let es = db.nodes[rhs].ty_sym;
    out.append("Array ");
    if ek == TyKind.ByteSlice {
        out.append("(Array UInt8)");
    } else if (ek == TyKind.Struct || ek == TyKind.Enum) && es >= 0 && es < db.symbols.len {
        write_lean_sym_ident(db, es, sym_has_emitted_ns_collision(db, st, es), out);
    } else {
        out.append(lean_ty_kind_name(ek));
    }
}

fn write_const_decl(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    all_cst: const i32[:],
    sym_id:  i32,
    out:     u8[>..]&,
) -> bool {
    guard sym_id >= 0 && sym_id < db.symbols.len else { return true; }
    let sym = db.symbols[sym_id];
    let node_id = sym.decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return true; }
    let rhs = db.nodes[node_id].first;
    guard rhs >= 0 else { return true; }
    let raw_ty = trim_ascii_ws(text_of(db, sym.type_span));
    if db.nodes[rhs].kind == AstKind.ArrayLit && raw_ty.len > 0 && (db.nodes[rhs].flags & ARRAY_LIT_FLAG_REPEAT) == 0 {
        let arr_raw = trim_ascii_ws(text_of(db, db.nodes[rhs].span));
        let col = sym_has_emitted_ns_collision(db, st, sym_id);
        if db.nodes[rhs].first < 0 && count_array_elems(arr_raw) > 256 {
            var name:       u8[>..] = [];
            var chunk_base: u8[>..] = [];
            write_lean_sym_ident(db, sym_id, col, name);
            write_sym_unquoted_base(db, sym_id, col, chunk_base);
            return write_chunked_array_const(name[..], chunk_base[..], raw_ty, arr_raw, out);
        }
        if count_child_nodes(db, rhs) > 256 {
            var name:       u8[>..] = [];
            var chunk_base: u8[>..] = [];
            write_lean_sym_ident(db, sym_id, col, name);
            write_sym_unquoted_base(db, sym_id, col, chunk_base);
            write_chunked_array_nodes(db, st, name[..], chunk_base[..], raw_ty, sym.type_span.file_id, rhs, out);
            return true;
        }
    }
    var head: u8[>..] = [];
    head.append("def ");
    write_lean_sym_ident(db, sym_id, sym_has_emitted_ns_collision(db, st, sym_id), head);
    head.append(" : ");
    if raw_ty.len > 0 { write_lean_type_sym(db, st, sym.type_span.file_id, raw_ty, head); }
    else if (db.nodes[rhs].flags & ARRAY_LIT_FLAG_SELF_TY) != 0 { write_own_array_lean_type(db, st, rhs, head); }
    else if !write_untyped_const_type(db, st, sym_id, rhs, head) { return false; }
    out.append(head[..]);
    out.append(" := ");
    write_inline_expr(db, st, rhs, out, false);
    out.append("\n\n");
    return true;
}

fn count_child_nodes(db: const CompilerDb&, node_id: i32) -> i32 {
    var n: i32 = 0;
    var cur = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        n = inc_i32(n);
        cur = db.nodes[cur].next;
    }
    return n;
}

// An array constant of more than 256 parsed elements, in chunks of 256
// joined by flatten, as write_chunked_array_const writes one the parser
// left as text: a single long #[...] takes Lean's elaborator past its
// recursion depth (goose-crypto's CAST5_S, 2048 words).
fn write_chunked_array_nodes(
    db:         const CompilerDb&,
    st:         const AnalysisState&,
    name:       const u8[:],
    chunk_base: const u8[:],
    raw_ty:     const u8[:],
    ty_file:    i32,
    rhs:        i32,
    out:        u8[>..]&,
) {
    var chunk_idx: i32 = 0;
    var in_chunk:  i32 = 0;
    var opened = false;
    var cur = db.nodes[rhs].first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if !opened || in_chunk >= 256 {
            if opened {
                out.append("]\n\n");
                chunk_idx = inc_i32(chunk_idx);
            }
            out.append("private def ");
            out.append(chunk_base);
            out.append("_c");
            format_int(out, chunk_idx);
            out.append(" : ");
            write_lean_type_sym(db, st, ty_file, raw_ty, out);
            out.append(" := #[");
            opened = true;
            in_chunk = 0;
        } else {
            out.append(", ");
            if (in_chunk % 16) == 0 { out.append("\n  "); }
        }
        write_inline_expr(db, st, cur, out, false);
        in_chunk = inc_i32(in_chunk);
        cur = db.nodes[cur].next;
    }
    if opened { out.append("]\n\n"); }
    out.append("def ");
    out.append(name);
    out.append(" : ");
    write_lean_type_sym(db, st, ty_file, raw_ty, out);
    out.append(" := (#[");
    for ci in inc_i32(chunk_idx) {
        if ci > 0 { out.append(", "); }
        out.append(chunk_base);
        out.append("_c");
        format_int(out, ci);
    }
    out.append("] : Array (");
    write_lean_type_sym(db, st, ty_file, raw_ty, out);
    out.append(")).flatten\n\n");
}

fn list_has_i32(xs: const i32[:], v: i32) -> bool {
    for i in xs.len {
        if xs[i] == v { return true; }
    }
    return false;
}

fn emit_push_unique_i32(xs: i32[>..]&, v: i32) {
    if v >= 0 && !list_has_i32(xs[..], v) {
        xs.push(v);
    }
}

// The types a type names, resolved where it is written: a bare name may
// be a type of several namespaces (goose_spec.md §11.1).
recursive fn collect_type_deps_from_str(
    db:       const CompilerDb&,
    raw_ty:   const u8[:],
    file_id:  i32,
    extra_ty: i32[>..]&,
    depth:    i32,
) {
    guard depth < 8 else { return; }
    let t, _ = strip_ty_quals(raw_ty);
    if slice_ends_with(t, "]") {
        let lb = find_outer_bracket(t);
        if lb > 0 {
            collect_type_deps_from_str(db, t[..lb], file_id, extra_ty, depth);
            return;
        }
    }
    let td = parse_type_desc(db, t, file_id);
    guard (td.kind == TyKind.Struct || td.kind == TyKind.Enum) && td.sym_id >= 0 && td.sym_id < db.symbols.len else {
        return;
    }
    collect_type_deps_from_sym(db, td.sym_id, extra_ty, depth);
}

// A struct or enum after the types of its fields.
recursive fn collect_type_deps_from_sym(db: const CompilerDb&, sid: i32, extra_ty: i32[>..]&, depth: i32) {
    guard depth < 8 && sid >= 0 && sid < db.symbols.len else { return; }
    if list_has_i32(extra_ty[..], sid) { return; }
    let dnode = db.symbols[sid].decl_node;
    if dnode >= 0 && dnode < db.nodes.len {
        var f = db.nodes[dnode].first;
        for step in db.nodes.len {
            guard f >= 0 && f < db.nodes.len else { break; }
            if db.nodes[f].kind == AstKind.FieldDecl {
                let fsp = db.nodes[f].aux_span;
                collect_type_deps_from_str(db, text_of(db, fsp), fsp.file_id, extra_ty, add_i32(depth, 1));
            }
            f = db.nodes[f].next;
        }
    }
    emit_push_unique_i32(extra_ty, sid);
}

recursive fn collect_node_deps(
    db:        const CompilerDb&,
    node_id:   i32,
    extra_ty:  i32[>..]&,
    extra_cst: i32[>..]&,
) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let n = db.nodes[node_id];
    if n.ty_sym >= 0 && n.ty_sym < db.symbols.len {
        let sk = db.symbols[n.ty_sym].kind;
        if sk == SymKind.StructSym || sk == SymKind.EnumSym {
            collect_type_deps_from_sym(db, n.ty_sym, extra_ty, 0);
        }
    }
    if const_is_declared(db, n.ref_sym) {
        emit_push_unique_i32(extra_cst, n.ref_sym);
    }
    if n.kind == AstKind.ParamDecl || n.kind == AstKind.FieldDecl || n.kind == AstKind.LetDecl {
        collect_type_deps_from_str(db, text_of(db, n.aux_span), n.aux_span.file_id, extra_ty, 0);
    }
    if n.kind == AstKind.StructLit {
        collect_type_deps_from_str(db, text_of(db, n.span), n.span.file_id, extra_ty, 0);
    }
    var child = n.first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        collect_node_deps(db, child, extra_ty, extra_cst);
        child = db.nodes[child].next;
    }
}

fn gather_all_deps(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    all_ty:  i32[>..]&,
    all_cst: i32[>..]&,
) {
    for ci in st.used_consts.len { emit_push_unique_i32(all_cst, st.used_consts[ci]); }
    for ti in st.used_types.len { emit_push_unique_i32(all_ty, st.used_types[ti]); }
    for ti in st.topo.len {
        let p = st.plans[st.topo[ti]];
        collect_node_deps(db, p.fn_node, all_ty, all_cst);
        let rsp = db.nodes[p.fn_node].aux_span;
        collect_type_deps_from_str(db, text_of(db, rsp), rsp.file_id, all_ty, 0);
    }
    var idx: i64 = 0;
    for step in db.symbols.len {
        guard idx < all_cst.len else { break; }
        let cid = all_cst[idx];
        let cnode = db.symbols[cid].decl_node;
        if cnode >= 0 && cnode < db.nodes.len {
            let tsp = db.symbols[cid].type_span;
            collect_type_deps_from_str(db, text_of(db, tsp), tsp.file_id, all_ty, 0);
            collect_node_deps(db, db.nodes[cnode].first, all_ty, all_cst);
        }
        idx = inc_i64(idx);
    }
}

// One declaration of a file translated, if hiss declares it, after what it
// names: a struct or enum it translates, a type alias of a type it does, a
// constant it declares (collect_decl_skips reports the others).
fn declare_target_decl(db: const CompilerDb&, decl: i32, all_ty: i32[>..]&, all_cst: i32[>..]&) {
    let k = db.nodes[decl].kind;
    let sym = db.nodes[decl].ref_sym;
    guard sym >= 0 && sym < db.symbols.len else { return; }
    var why: u8[..256] = [];
    if k == AstKind.StructDecl || k == AstKind.EnumDecl || k == AstKind.TypeAlias {
        let bad, _ = type_decl_problem(db, decl, why);
        guard !bad else { return; }
        if k == AstKind.TypeAlias {
            let tsp = db.symbols[sym].type_span;
            collect_type_deps_from_str(db, text_of(db, tsp), tsp.file_id, all_ty, 0);
            emit_push_unique_i32(all_ty, sym);
        } else {
            collect_type_deps_from_sym(db, sym, all_ty, 0);
        }
        return;
    }
    guard (k == AstKind.ConstDecl || k == AstKind.LetDecl) && const_is_declared(db, sym) else { return; }
    declare_const_with_deps(db, sym, all_ty, all_cst, 0);
}

// A constant hiss declares, after the types and constants it names, which
// may be another file's (--follow-imports): a name in an initializer is
// resolved where it is written, as const_problem resolves it.
recursive fn declare_const_with_deps(db: const CompilerDb&, sym: i32, all_ty: i32[>..]&, all_cst: i32[>..]&, depth: i32) {
    guard depth < 32 && !list_has_i32(all_cst[..], sym) else { return; }
    let tsp = db.symbols[sym].type_span;
    collect_type_deps_from_str(db, text_of(db, tsp), tsp.file_id, all_ty, 0);
    let decl = db.symbols[sym].decl_node;
    let rhs = if decl >= 0 && decl < db.nodes.len { db.nodes[decl].first } else { -1 };
    collect_node_deps(db, rhs, all_ty, all_cst);
    declare_named_consts(db, rhs, all_ty, all_cst, depth);
    emit_push_unique_i32(all_cst, sym);
}

recursive fn declare_named_consts(db: const CompilerDb&, node_id: i32, all_ty: i32[>..]&, all_cst: i32[>..]&, depth: i32) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    if db.nodes[node_id].kind == AstKind.Ident {
        let sp = db.nodes[node_id].span;
        let named = find_symbol_in_file(db, sp.file_id, trim_ascii_ws(text_of(db, sp)));
        if const_is_declared(db, named) { declare_const_with_deps(db, named, all_ty, all_cst, inc_i32(depth)); }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        declare_named_consts(db, child, all_ty, all_cst, depth);
        child = db.nodes[child].next;
    }
}

// Every declaration of the files translated that hiss declares, whether or
// not a function it translates uses it, so that the module mirrors the
// file and proofs can name its types and constants. Not under --fn, whose
// module holds what the selected functions use.
fn declare_target_decls(db: const CompilerDb&, all_ty: i32[>..]&, all_cst: i32[>..]&) {
    for fi in db.files.len {
        guard db.files[fi].is_target else { continue; }
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            declare_target_decl(db, cur, all_ty, all_cst);
            cur = db.nodes[cur].next;
        }
    }
}

// The constants the field defaults of the module's structures name, which
// the structure declares (default_in_structure), whatever brought the
// structure in: another file's (--follow-imports) that a declaration of
// the file holds, too.
fn declare_default_consts(db: const CompilerDb&, all_ty: i32[>..]&, all_cst: i32[>..]&) {
    var ti: i64 = 0;
    for step in db.symbols.len {
        guard ti < all_ty.len else { break; }
        let sym = all_ty[ti];
        let snode = db.symbols[sym].decl_node;
        if db.symbols[sym].kind == SymKind.StructSym && snode >= 0 && snode < db.nodes.len {
            var f = db.nodes[snode].first;
            for fstep in db.nodes.len {
                guard f >= 0 && f < db.nodes.len else { break; }
                let def_n = db.nodes[f].first;
                if db.nodes[f].kind == AstKind.FieldDecl && def_n >= 0 && default_in_structure(db, def_n, 0) {
                    declare_named_consts(db, def_n, all_ty, all_cst, 0);
                }
                f = db.nodes[f].next;
            }
        }
        ti = inc_i64(ti);
    }
}

// The constant a name in an initializer refers to, among `all_cst`, or -1.
fn const_ref_index(db: const CompilerDb&, node_id: i32, all_cst: const i32[:]) -> i64 {
    guard db.nodes[node_id].kind == AstKind.Ident else { return -1; }
    let sp = db.nodes[node_id].span;
    let sym = find_symbol_in_file(db, sp.file_id, trim_ascii_ws(text_of(db, sp)));
    for i in all_cst.len {
        if all_cst[i] == sym { return i; }
    }
    return -1;
}

recursive fn visit_const_deps(db: const CompilerDb&, node_id: i32, all_cst: const i32[:], seen: u8[>..]&, sorted: i32[>..]&, depth: i32) {
    guard node_id >= 0 && node_id < db.nodes.len && depth < 64 else { return; }
    let ci = const_ref_index(db, node_id, all_cst);
    if ci >= 0 && seen[ci] == 0 {
        seen[ci] = 1;
        let decl = db.symbols[all_cst[ci]].decl_node;
        if decl >= 0 && decl < db.nodes.len { visit_const_deps(db, db.nodes[decl].first, all_cst, seen, sorted, inc_i32(depth)); }
        sorted.push(all_cst[ci]);
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        visit_const_deps(db, child, all_cst, seen, sorted, inc_i32(depth));
        child = db.nodes[child].next;
    }
}

// The module's constants, each after those its initializer names, in their
// order otherwise (it is that already for the constants functions use).
fn sort_consts_by_deps(db: const CompilerDb&, all_cst: i32[>..]&) {
    var seen:   u8[>..]  = [];
    var sorted: i32[>..] = [];
    for i in all_cst.len { seen.push(0); }
    for i in all_cst.len {
        guard seen[i] == 0 else { continue; }
        seen[i] = 1;
        let decl = db.symbols[all_cst[i]].decl_node;
        if decl >= 0 && decl < db.nodes.len { visit_const_deps(db, db.nodes[decl].first, all_cst[..], seen, sorted, 0); }
        sorted.push(all_cst[i]);
    }
    all_cst.clear();
    for c in sorted { all_cst.push(c); }
}

fn write_skip_entry(db: const CompilerDb&, plan: const FnPlan, out: u8[>..]&, diags: u8[>..]&) {
    let fname = trim_ascii_ws(text_of(db, db.nodes[plan.fn_node].span));
    let fpath = file_path_of(db, plan.file_id);
    out.append("-- hiss: skipped ");
    write_comment_text(out, fname);
    out.append(": unsupported ");
    write_comment_text(out, plan.skip_reason[..]);
    out.append(" (");
    write_comment_text(out, fpath);
    out.append(":");
    format_int(out, plan.skip_line);
    out.append(":");
    format_int(out, plan.skip_col);
    out.append(")\n");

    diags.append(fpath);
    diags.append(":");
    format_int(diags, plan.skip_line);
    diags.append(":");
    format_int(diags, plan.skip_col);
    diags.append(": hiss: unsupported ");
    diags.append(plan.skip_reason[..]);
    diags.append(" (in ");
    diags.append(fname);
    diags.append(")\n");
}

// A declaration hiss leaves out (collect_decl_skips), as a function's skip
// is written: "-- hiss: skipped struct Opt: unsupported field Opt.a: i64?
// (f.goose:1:15)" in the header, and on stderr "f.goose:1:15: hiss:
// unsupported field Opt.a: i64? (in struct Opt)".
fn write_decl_skip_entry(db: const CompilerDb&, d: const DeclSkip, out: u8[>..]&, diags: u8[>..]&) {
    let name = trim_ascii_ws(text_of(db, d.name));
    let fpath = file_path_of(db, d.file_id);
    out.append("-- hiss: skipped ");
    out.append(d.kind[..]);
    out.append(" ");
    write_comment_text(out, name);
    out.append(": unsupported ");
    write_comment_text(out, d.reason[..]);
    out.append(" (");
    write_comment_text(out, fpath);
    out.append(":");
    format_int(out, d.line);
    out.append(":");
    format_int(out, d.col);
    out.append(")\n");

    diags.append(fpath);
    diags.append(":");
    format_int(diags, d.line);
    diags.append(":");
    format_int(diags, d.col);
    diags.append(": hiss: unsupported ");
    diags.append(d.reason[..]);
    diags.append(" (in ");
    diags.append(d.kind[..]);
    diags.append(" ");
    diags.append(name);
    diags.append(")\n");
}

// The module header lists, beside the skips, what has no translated body:
// an extern fn declared opaque, and one whose calls are a Hiss builtin.
fn write_extern_entry(db: const CompilerDb&, plan: const FnPlan, out: u8[>..]&) {
    let fname = trim_ascii_ws(text_of(db, db.nodes[plan.fn_node].span));
    out.append(if plan.builtin_extern { "-- hiss: builtin " } else { "-- hiss: opaque " });
    write_comment_text(out, fname);
    if plan.builtin_extern {
        out.append(": calls are the builtin ");
        out.append(lean_scalar_builtin_name(fname));
    } else if is_pure_extern_fn(db, plan.fn_node) {
        out.append(": extern pure fn");
    } else {
        out.append(": extern fn with effects, an IO action");
    }
    out.append(", C symbol ");
    write_comment_text(out, extern_c_symbol(db, plan.fn_node));
    out.append(" (");
    write_comment_text(out, file_path_of(db, plan.file_id));
    out.append(":");
    format_int(out, db.nodes[plan.fn_node].span.line);
    out.append(":");
    format_int(out, db.nodes[plan.fn_node].span.col);
    out.append(")\n");
}

// Whether the module declares an `extern pure fn`, whose callers Lean must
// mark noncomputable (write_extern_decl).
fn declares_pure_extern(db: const CompilerDb&, st: const AnalysisState&) -> bool {
    for ti in st.topo.len {
        if is_pure_extern_fn(db, st.plans[st.topo[ti]].fn_node) { return true; }
    }
    return false;
}

fn fn_is_io_entry_main(db: const CompilerDb&, st: const AnalysisState&, plan: const FnPlan) -> bool {
    guard st.allow_io && plan.ret_is_void && plan.mut_ref_count == 0 && !plan.mangle_arity && !plan.mangle_types else {
        return false;
    }
    guard count_fn_params(db, plan.fn_node) == 0 else { return false; }
    guard plan.uses_io else { return false; }
    guard strip_ns_prefix(text_of(db, db.nodes[plan.fn_node].span)) == "main" else { return false; }
    return !fn_has_emitted_ns_collision(db, st, plan.fn_sym);
}

// Skips decided while writing a function (ec_set_err: an assignment target,
// `return ... from`, an expression too long to lower) are decided before
// anything is written, so that they reach the function's callers, as any
// other skip does, and `hiss check`, which writes nothing, reports them.
// Repeats while that skips more.
fn settle_emit_skips(db: const CompilerDb&, st: AnalysisState&) {
    var buf: u8[>..] = [];
    var err: u8[>..] = [];
    for round in inc_i64(st.plans.len) {
        var changed = false;
        for ti in st.topo.len {
            let idx = st.topo[ti];
            buf.clear();
            err.clear();
            if !write_fn_def(db, st, st.plans[idx], buf, err) {
                mark_skip(st.plans[idx], err[..], db.nodes[st.plans[idx].fn_node].span);
                changed = true;
            }
        }
        if !changed { return; }
        finish_analysis(db, st);
    }
}

// Writes the module, every function hiss skipped and every declaration it
// left out (`decls`, collect_decl_skips) listed in its header and on
// `diags`. True if nothing was left out.
fn emit_lean_module(
    db:          const CompilerDb&,
    st:          AnalysisState&,
    decls:       const DeclSkip[:],
    version_str: const u8[:],
    path:        const u8[:],
    ns_override: const u8[:],
    out:         u8[>..]&,
    diags:       u8[>..]&,
) -> bool {
    out.clear();
    diags.clear();
    out.append("-- Generated by hiss ");
    out.append(version_str);
    out.append(" from ");
    write_comment_text(out, path);
    out.append(". Do not edit.\n");
    var any_skipped = decls.len > 0;
    for i in st.plans.len {
        if st.plans[i].selected && st.plans[i].skipped {
            any_skipped = true;
            write_skip_entry(db, st.plans[i], out, diags);
        } else if st.plans[i].builtin_extern || (st.plans[i].selected && is_extern_fn(db, st.plans[i].fn_node)) {
            write_extern_entry(db, st.plans[i], out);
        }
    }
    for d in decls { write_decl_skip_entry(db, d, out, diags); }
    out.append("import Hiss\n");
    out.append("open Hiss\n");
    let nc_section = declares_pure_extern(db, st);
    if nc_section {
        out.append("-- What calls an extern pure fn has no Lean code: the section marks it noncomputable.\n");
        out.append("noncomputable section\n");
    }
    out.append("namespace ");
    var ns_buf: u8[>..] = [];
    write_lean_namespace(db, path, ns_override, ns_buf);
    out.append(ns_buf[..]);
    out.append("\n\n");
    if st.allow_io {
        var any_io = false;
        for ti in st.topo.len {
            if st.plans[st.topo[ti]].uses_io { any_io = true; }
        }
        if any_io {
            out.append("private def _ioFmtBytes (a : Array UInt8) : String := String.fromUTF8Lossy (ByteArray.mk a)\n");
            out.append("local instance : MonadLift Res (ExceptT Abort IO) where\n");
            out.append("  monadLift\n");
            out.append("    | .ok v => pure v\n");
            out.append("    | .error e => throw e\n\n");
        }
    }
    var all_ty:  i32[>..] = [];
    var all_cst: i32[>..] = [];
    gather_all_deps(db, st, all_ty, all_cst);
    if !st.fn_filtered { declare_target_decls(db, all_ty, all_cst); }
    declare_default_consts(db, all_ty, all_cst);
    sort_consts_by_deps(db, all_cst);
    // What the module declares is what every use consults, so that a name
    // mangled for a namespace collision (sym_has_emitted_ns_collision) is
    // mangled alike in its declaration and its uses.
    st.used_types.clear();
    for ti in all_ty.len { st.used_types.push(all_ty[ti]); }
    st.used_consts.clear();
    for ci in all_cst.len { st.used_consts.push(all_cst[ci]); }
    // Scalar and string constants first, which struct field defaults may
    // name, then the types, then the constants of a struct, an enum or an
    // array type, or naming one (const_is_late), each after what it names.
    for ci in all_cst.len {
        if !const_is_late(db, all_cst[ci]) && !write_const_decl(db, st, all_cst[..], all_cst[ci], out) { any_skipped = true; }
    }
    for ti in all_ty.len {
        write_type_decl(db, st, all_ty[..], all_ty[ti], out);
    }
    for ci in all_cst.len {
        if const_is_late(db, all_cst[ci]) && !write_const_decl(db, st, all_cst[..], all_cst[ci], out) { any_skipped = true; }
    }
    var fn_buf:  u8[>..] = [];
    var err_buf: u8[>..] = [];
    var has_io_main = false;
    for ti in st.topo.len {
        let p = st.plans[st.topo[ti]];
        fn_buf.clear();
        err_buf.clear();
        if write_fn_def(db, st, p, fn_buf, err_buf) {
            out.append(fn_buf[..]);
            out.append("\n");
            if fn_is_io_entry_main(db, st, p) { has_io_main = true; }
        } else {
            // settle_emit_skips decided these already; counted as skipped
            // all the same if one is left.
            any_skipped = true;
            mark_skip(st.plans[st.topo[ti]], err_buf[..], db.nodes[p.fn_node].span);
            write_skip_entry(db, st.plans[st.topo[ti]], out, diags);
        }
    }
    out.append("end ");
    out.append(ns_buf[..]);
    out.append("\n");
    if has_io_main && ns_buf.len > 0 {
        out.append("\ndef main : IO Unit := ");
        out.append(ns_buf[..]);
        out.append(".main\n");
    }
    if nc_section { out.append("end\n"); }
    return !any_skipped;
}
