// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Lean 4 module emitter for structs, plain enums, scalar consts, and functions.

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
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        if call_has_mut_ref(db, st, node_id) { return true; }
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
    for step in 16 {
        let part, tail, has_comma = split_at_str(rest, ",");
        if !first { out.append(", "); }
        write_lean_ident(out, part);
        first = false;
        if !has_comma { break; }
        rest = tail;
    }
    out.append(")");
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
    let rhs = node_id;
    guard rhs >= 0 && (db.nodes[rhs].kind == AstKind.CallExpr || db.nodes[rhs].kind == AstKind.UfcsCallExpr) else {
        return false;
    }
    let cname = trim_ascii_ws(text_of(db, db.nodes[rhs].span));
    let pidx = find_plan_by_node(db, st, rhs);
    guard pidx >= 0 && st.plans[pidx].mut_ref_count > 0 else { return false; }
    let callee = st.plans[pidx];
    var mr_tmps: u8[..64][..16] = [];
    var mr_tgts: u8[..64][..16] = [];
    collect_mut_ref_bindings(db, st, ec, rhs, pidx, mr_tmps, mr_tgts);
    var call_args: u8[>..] = [];
    var acur = db.nodes[rhs].first;
    for step in db.nodes.len {
        guard acur >= 0 && acur < db.nodes.len else { break; }
        call_args.append(" ");
        if needs_sc_lower(db, st, acur) {
            var av: u8[>..] = [];
            lower_expr_to_val(db, st, ec, acur, depth, out, av);
            call_args.append("(");
            call_args.append(av[..]);
            call_args.append(")");
        } else {
            write_inline_expr(db, st, acur, call_args, true);
        }
        acur = db.nodes[acur].next;
    }
    var ret_tmps: u8[..64][..16] = [];
    var ret_tgts: u8[..64][..16] = [];
    write_indent(out, depth);
    out.append("let ");
    let total_outs = add_i32(callee.ret_count, mr_tmps.len as i32);
    if total_outs > 1 { out.append("("); }
    var first = true;
    if !callee.ret_is_void {
        if lhs_raw.len > 0 {
            var rest = lhs_raw;
            for step in 16 {
                let part, tail, has_comma = split_at_str(rest, ",");
                if !first { out.append(", "); }
                if is_let && !is_mut {
                    write_lean_ident(out, part);
                } else {
                    var tb: u8[..64] = [];
                    write_tmp_name(ec, tb);
                    ret_tmps.push(tb);
                    var gb: u8[..64] = [];
                    copy_bounded_str(gb, trim_ascii_ws(part));
                    ret_tgts.push(gb);
                    out.append(tb[..]);
                }
                first = false;
                if !has_comma { break; }
                rest = tail;
            }
        } else {
            for ri in callee.ret_count {
                if !first { out.append(", "); }
                out.append("_");
                first = false;
            }
        }
    }
    for i in mr_tmps.len {
        if !first { out.append(", "); }
        out.append(mr_tmps[i][..]);
        first = false;
    }
    if total_outs > 1 { out.append(")"); }
    out.append(if callee.may_abort { " ← " } else { " := " });
    write_plan_ident(db, st, pidx, out);
    out.append(call_args[..]);
    out.append("\n");
    for i in ret_tmps.len {
        if ret_tgts[i][..] == "_" { continue; }
        write_indent(out, depth);
        if is_let && is_mut { out.append("let mut "); }
        write_lean_ident(out, ret_tgts[i][..]);
        out.append(" := ");
        out.append(ret_tmps[i][..]);
        out.append("\n");
    }
    for i in mr_tmps.len {
        write_indent(out, depth);
        write_lean_ident(out, mr_tgts[i][..]);
        out.append(" := ");
        out.append(mr_tmps[i][..]);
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
        if else_n >= 0 && db.nodes[else_n].kind == AstKind.IfExpr && if_expr_has_return(db, else_n) {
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

fn write_let_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    let rhs = db.nodes[node_id].first;
    let lhs_raw = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    if write_mut_ref_rebind_call(db, st, ec, rhs, lhs_raw, true, depth, out, db.nodes[node_id].op_tok == TOK_VAR) { return; }
    if rhs >= 0 && db.nodes[rhs].kind == AstKind.IfExpr && if_expr_has_return(db, rhs) {
        write_indent(out, depth);
        out.append("let mut ");
        write_let_lhs(out, lhs_raw);
        let ann = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
        if ann.len > 0 {
            out.append(" : ");
            write_lean_type(ann, out);
        }
        out.append(" := default\n");
        write_if_expr_into_var(db, st, ec, rhs, lhs_raw, depth, false, out);
        return;
    }
    var rv: u8[>..] = [];
    emit_cond_val(db, st, ec, rhs, depth, out, rv);
    write_indent(out, depth);
    out.append(if db.nodes[node_id].op_tok == TOK_VAR { "let mut " } else { "let " });
    write_let_lhs(out, lhs_raw);
    let ann = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
    if ann.len > 0 {
        out.append(" : ");
        write_lean_type(ann, out);
    } else if db.nodes[node_id].ty_kind == TyKind.I64 && rhs >= 0 && db.nodes[rhs].kind == AstKind.IntLit {
        out.append(" : Int64");
    } else if db.nodes[node_id].ty_kind == TyKind.Bool && slice_find(lhs_raw, ",") < 0
        && rhs >= 0 && db.nodes[rhs].kind == AstKind.BinaryExpr
        && (db.nodes[rhs].op_tok == TOK_LT || db.nodes[rhs].op_tok == TOK_LE
            || db.nodes[rhs].op_tok == TOK_GT || db.nodes[rhs].op_tok == TOK_GE) {
        out.append(" : Bool");
    }
    out.append(" := ");
    out.append(rv[..]);
    out.append("\n");
}

fn write_field_update(
    out:   u8[>..]&,
    base:  const u8[:],
    field: const u8[:],
    val:   const u8[:],
    depth: i32,
) {
    write_indent(out, depth);
    write_lean_ident(out, base);
    out.append(" := { ");
    write_lean_ident(out, base);
    out.append(" with ");
    write_lean_ident(out, field);
    out.append(" := ");
    out.append(val);
    out.append(" }\n");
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
    let base_raw, field_raw, _ = split_at_str(lhs, ".");
    let base = trim_ascii_ws(base_raw);
    let field = trim_ascii_ws(field_raw);
    if op == TOK_ASSIGN {
        var rv: u8[>..] = [];
        emit_cond_val(db, st, ec, rhs, depth, out, rv);
        write_field_update(out, base, field, rv[..], depth);
        return;
    }
    let bin_op = compound_to_bin_op(op);
    var rv: u8[>..] = [];
    if op != TOK_INC && op != TOK_DEC {
        emit_cond_val(db, st, ec, rhs, depth, out, rv);
    } else {
        rv.append("1");
    }
    let dbg_fn = if st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
        debug_bin_helper(bin_op)
    } else {
        ""
    };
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
        write_lean_ident(out, base);
        out.append(".");
        write_lean_ident(out, field);
        out.append(" (");
        out.append(rv[..]);
        out.append(")\n");
        write_field_update(out, base, field, tmp[..], depth);
        return;
    }
    var expr: u8[>..] = [];
    if bin_op == TOK_SHL || bin_op == TOK_SHR {
        expr.append(if bin_op == TOK_SHL { "Hiss.shl " } else { "Hiss.shr " });
        write_lean_ident(expr, base);
        expr.append(".");
        write_lean_ident(expr, field);
        expr.append(" (");
        expr.append(rv[..]);
        expr.append(")");
    } else {
        write_lean_ident(expr, base);
        expr.append(".");
        write_lean_ident(expr, field);
        write_lean_bin_op(expr, bin_op);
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
    let rhs = db.nodes[node_id].first;
    let base = if rhs >= 0 { db.nodes[rhs].next } else { -1 };
    let idx = if base >= 0 { db.nodes[base].next } else { -1 };
    guard base >= 0 && idx >= 0 else { return; }
    var bv: u8[>..] = [];
    var iv: u8[>..] = [];
    var rv: u8[>..] = [];
    emit_cond_val(db, st, ec, base, depth, out, bv);
    emit_cond_val(db, st, ec, idx, depth, out, iv);
    emit_cond_val(db, st, ec, rhs, depth, out, rv);
    if db.nodes[base].kind == AstKind.FieldExpr {
        let snode = db.nodes[base].first;
        let field = trim_ascii_ws(text_of(db, db.nodes[base].aux_span));
        let sname = trim_ascii_ws(text_of(db, db.nodes[snode].span));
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
        out.append(rv[..]);
        out.append(")\n");
        write_field_update(out, sname, field, tmp[..], depth);
        return;
    }
    write_indent(out, depth);
    write_lean_ident(out, text_of(db, db.nodes[base].span));
    out.append(" := (← Hiss.set ");
    out.append(bv[..]);
    out.append(" (");
    out.append(iv[..]);
    out.append(") (");
    out.append(rv[..]);
    out.append("))\n");
}

fn write_assign_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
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
        if write_mut_ref_rebind_call(db, st, ec, rhs, lhs, false, depth, out) { return; }
        var rv: u8[>..] = [];
        emit_cond_val(db, st, ec, rhs, depth, out, rv);
        if slice_find(lhs, ",") >= 0 {
            var tmps: u8[..64][..16] = [];
            var tgts: u8[..64][..16] = [];
            var rest = lhs;
            for step in 16 {
                let part, tail, has_comma = split_at_str(rest, ",");
                var tb: u8[..64] = [];
                write_tmp_name(ec, tb);
                tmps.push(tb);
                var gb: u8[..64] = [];
                copy_bounded_str(gb, trim_ascii_ws(part));
                tgts.push(gb);
                if !has_comma { break; }
                rest = tail;
            }
            write_indent(out, depth);
            out.append("let (");
            for i in tmps.len {
                if i > 0 { out.append(", "); }
                out.append(tmps[i][..]);
            }
            out.append(") := ");
            out.append(rv[..]);
            out.append("\n");
            for i in tmps.len {
                if tgts[i][..] == "_" { continue; }
                write_indent(out, depth);
                write_lean_ident(out, tgts[i][..]);
                out.append(" := ");
                out.append(tmps[i][..]);
                out.append("\n");
            }
            return;
        }
        write_indent(out, depth);
        write_lean_ident(out, lhs);
        out.append(" := ");
        out.append(rv[..]);
        out.append("\n");
        return;
    }
    let bin_op = compound_to_bin_op(op);
    var rv: u8[>..] = [];
    if op != TOK_INC && op != TOK_DEC {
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
        write_lean_ident(out, lhs);
        out.append(" (");
        out.append(rv[..]);
        out.append("))\n");
        return;
    }
    if bin_op == TOK_DIV || bin_op == TOK_MOD {
        out.append("(← ");
        out.append(if bin_op == TOK_DIV { "Hiss.div " } else { "Hiss.emod " });
        write_lean_ident(out, lhs);
        out.append(" (");
        out.append(rv[..]);
        out.append("))\n");
        return;
    }
    if bin_op == TOK_SHL || bin_op == TOK_SHR {
        out.append(if bin_op == TOK_SHL { "Hiss.shl " } else { "Hiss.shr " });
        write_lean_ident(out, lhs);
        out.append(" (");
        out.append(rv[..]);
        out.append(")\n");
        return;
    }
    write_lean_ident(out, lhs);
    write_lean_bin_op(out, bin_op);
    out.append("(");
    out.append(rv[..]);
    out.append(")\n");
}

fn emit_return_vals(ec: const EmitCtx&, vals: const u8[:], total: i32, depth: i32, out: u8[>..]&) {
    var combined: u8[>..] = [];
    combined.append(vals);
    var n = total;
    for i in ec.mut_ref_names.len {
        if n > 0 { combined.append(", "); }
        write_lean_ident(combined, ec.mut_ref_names[i][..]);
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
    let c0 = db.nodes[node_id].first;
    let has_defers = !ec.in_defer && ec.defer_nodes.len > 0;
    if has_defers {
        var rtmps: u8[..64][..16] = [];
        var cur = c0;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            var ev: u8[>..] = [];
            emit_cond_val(db, st, ec, cur, depth, out, ev);
            var tb: u8[..64] = [];
            write_tmp_name(ec, tb);
            write_indent(out, depth);
            out.append("let ");
            out.append(tb[..]);
            out.append(" := ");
            out.append(ev[..]);
            out.append("\n");
            rtmps.push(tb);
            cur = db.nodes[cur].next;
        }
        ec.in_defer = true;
        let dc = ec.defer_nodes.len;
        for step in dc {
            let di = sub_i64(dec_i64(dc), step);
            write_block_stmts(db, st, ec, ec.defer_nodes[di], depth, out);
        }
        ec.in_defer = false;
        var vals:  u8[>..] = [];
        var total: i32     = 0;
        for i in rtmps.len {
            if total > 0 { vals.append(", "); }
            vals.append(rtmps[i][..]);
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
        let iter_n = db.nodes[node_id].first;
        let body_n = if iter_n >= 0 { db.nodes[iter_n].next } else { -1 };
        {
            var iv: u8[>..] = [];
            emit_cond_val(db, st, ec, iter_n, depth, out, iv);
            if (flags & FOR_FLAG_ELEM_IDX) != 0 {
                let braw, iraw, _ = split_at_str(vraw, ",");
                let bn_raw = trim_ascii_ws(braw);
                let bn = if bn_raw.len > 1 && bn_raw[0] == '&' { trim_ascii_ws(bn_raw[1..]) } else { bn_raw };
                let iname = trim_ascii_ws(iraw);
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
                        write_lean_ident(out, text_of(db, db.symbols[esym].name_span));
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
            } else {
                write_indent(out, depth);
                out.append("for ");
                if vn == "_" { out.append("_"); } else { write_lean_ident(out, vn); }
                out.append(" in ");
                out.append(iv[..]);
                out.append(" do\n");
            }
        }
        write_block_stmts(db, st, ec, body_n, add_i32(depth, 1), out);
        return;
    }
    var body_n: i32 = -1;
    {
        var lo_buf: u8[>..] = [];
        var hi_buf: u8[>..] = [];
        if (flags & FOR_FLAG_TWO_ARG) != 0 {
            let lo_n = db.nodes[node_id].first;
            let hi_n = if lo_n >= 0 { db.nodes[lo_n].next } else { -1 };
            body_n = if hi_n >= 0 { db.nodes[hi_n].next } else { -1 };
            emit_i64_bound(db, st, ec, lo_n, depth, out, lo_buf);
            emit_i64_bound(db, st, ec, hi_n, depth, out, hi_buf);
        } else {
            let hi_n = db.nodes[node_id].first;
            body_n = if hi_n >= 0 { db.nodes[hi_n].next } else { -1 };
            lo_buf.append("0");
            emit_i64_bound(db, st, ec, hi_n, depth, out, hi_buf);
        }
        var kn: u8[>..] = [];
        fresh_tmp(ec, kn);
        write_indent(out, depth);
        out.append("for ");
        out.append(kn[..]);
        out.append(" in [0 : Hiss.rangeCount (");
        out.append(lo_buf[..]);
        out.append(") (");
        out.append(hi_buf[..]);
        out.append(")] do\n");
        if vn != "_" {
            write_indent(out, add_i32(depth, 1));
            out.append("let ");
            write_lean_ident(out, vn);
            let ltk = db.nodes[node_id].ty_kind;
            if is_int_ty(ltk) && ltk != TyKind.I64 {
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
    write_block_stmts(db, st, ec, body_n, add_i32(depth, 1), out);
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
    if name == "assert" && k == AstKind.CallExpr {
        var cv: u8[>..] = [];
        emit_cond_val(db, st, ec, db.nodes[node_id].first, depth, out, cv);
        write_indent(out, depth);
        out.append("Hiss.assert (");
        out.append(cv[..]);
        out.append(")\n");
        return;
    }
    if k == AstKind.UfcsCallExpr
        && (name == "push" || name == "append" || name == "pop" || name == "clear" || name == "resize") {
        let recv = db.nodes[node_id].first;
        let arg0 = if recv >= 0 { db.nodes[recv].next } else { -1 };
        let is_buf_recv = recv >= 0
            && (db.nodes[recv].ty_kind == TyKind.ByteBuf || (db.nodes[recv].flags & IDENT_FLAG_BUF) != 0);
        if is_buf_recv {
            var rv_buf: u8[>..] = [];
            write_inline_expr(db, st, recv, rv_buf, false);
            var expr: u8[>..] = [];
            let is_mon = name == "pop" || name == "resize";
            if name == "pop" {
                expr.append("Hiss.pop ");
                expr.append(rv_buf[..]);
            } else if name == "clear" {
                expr.append("#[]");
            } else if name == "resize" {
                var av: u8[>..] = [];
                emit_cond_val(db, st, ec, arg0, depth, out, av);
                expr.append("Hiss.resize ");
                expr.append(rv_buf[..]);
                expr.append(" (");
                expr.append(av[..]);
                expr.append(")");
            } else {
                var av: u8[>..] = [];
                emit_cond_val(db, st, ec, arg0, depth, out, av);
                expr.append(rv_buf[..]);
                expr.append(if name == "push" { ".push (" } else { " ++ (" });
                expr.append(av[..]);
                expr.append(")");
            }
            if db.nodes[recv].kind == AstKind.FieldExpr {
                let snode = db.nodes[recv].first;
                let field = trim_ascii_ws(text_of(db, db.nodes[recv].aux_span));
                let sname = trim_ascii_ws(text_of(db, db.nodes[snode].span));
                if is_mon {
                    var tmp: u8[..64] = [];
                    write_tmp_name(ec, tmp);
                    write_indent(out, depth);
                    out.append("let ");
                    out.append(tmp[..]);
                    out.append(" ← ");
                    out.append(expr[..]);
                    out.append("\n");
                    write_field_update(out, sname, field, tmp[..], depth);
                } else {
                    write_field_update(out, sname, field, expr[..], depth);
                }
                return;
            }
            write_indent(out, depth);
            write_lean_ident(out, text_of(db, db.nodes[recv].span));
            out.append(if is_mon { " := (← " } else { " := " });
            out.append(expr[..]);
            out.append(if is_mon { ")\n" } else { "\n" });
            return;
        }
    }
    if write_mut_ref_rebind_call(db, st, ec, node_id, "", true, depth, out) { return; }
    let pidx = find_plan_by_node(db, st, node_id);
    let monadic = is_abort_callee_node(db, st, node_id);
    var call_args: u8[>..] = [];
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        call_args.append(" ");
        if needs_sc_lower(db, st, child) {
            var av: u8[>..] = [];
            lower_expr_to_val(db, st, ec, child, depth, out, av);
            call_args.append("(");
            call_args.append(av[..]);
            call_args.append(")");
        } else {
            write_inline_expr(db, st, child, call_args, true);
        }
        child = db.nodes[child].next;
    }
    write_indent(out, depth);
    out.append(if monadic { "let _ ← " } else { "let _ := " });
    if pidx >= 0 && pidx < st.plans.len {
        write_plan_ident(db, st, pidx, out);
    } else {
        write_lean_ident(out, name);
    }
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
    write_block_stmts(db, st, ec, then_n, add_i32(depth, 1), out);
    if else_n >= 0 {
        write_indent(out, depth);
        if db.nodes[else_n].kind == AstKind.IfStmt {
            out.append("else\n");
            write_if_stmt(db, st, ec, else_n, add_i32(depth, 1), out);
        } else {
            out.append("else\n");
            write_block_stmts(db, st, ec, else_n, add_i32(depth, 1), out);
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
                if p == "_" || p == vname {
                    covered = true;
                    break;
                }
                let _, after_dot, has_dot = split_at_str(p, ".");
                if has_dot && trim_ascii_ws(after_dot) == vname {
                    covered = true;
                    break;
                }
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

recursive fn write_match_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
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
    if arm_count > 16 && (is_pure_enum_match(db, node_id, scrut_sym) || is_pure_literal_match(db, node_id, true)) {
        write_indent(out, depth);
        out.append("match ");
        out.append(stmp[..]);
        out.append(" with\n");
        var arm = db.nodes[scrut].next;
        for idx in arm_count {
            guard arm >= 0 && arm < db.nodes.len else { break; }
            let pat_raw = text_of(db, db.nodes[arm].span);
            let body = db.nodes[arm].first;
            write_indent(out, depth);
            out.append("| ");
            {
                var pbuf: u8[>..] = [];
                write_lean_match_pat_list(db, scrut_sym, pat_raw, pbuf);
                out.append(pbuf[..]);
            }
            out.append(" =>\n");
            if body >= 0 && db.nodes[body].kind == AstKind.Block {
                write_block_stmts(db, st, ec, body, add_i32(depth, 1), out);
            } else {
                write_stmt(db, st, ec, body, add_i32(depth, 1), out);
            }
            arm = db.nodes[arm].next;
        }
        return;
    }
    var arm = db.nodes[scrut].next;
    var first = true;
    for idx in arm_count {
        guard arm >= 0 && arm < db.nodes.len else { break; }
        let pat_raw = text_of(db, db.nodes[arm].span);
        let body = db.nodes[arm].first;
        let is_else = is_pat_wildcard(pat_raw) || (exhaustive && inc_i32(idx) == arm_count && !first);
        write_indent(out, depth);
        if is_else {
            out.append(if first { "if true then\n" } else { "else\n" });
            if body >= 0 && db.nodes[body].kind == AstKind.Block {
                write_block_stmts(db, st, ec, body, add_i32(depth, 1), out);
            } else {
                write_stmt(db, st, ec, body, add_i32(depth, 1), out);
            }
            break;
        }
        out.append(if first { "if " } else { "else if " });
        write_match_pat_cond(db, scrut_sym, stmp[..], pat_raw, out);
        out.append(" then\n");
        if body >= 0 && db.nodes[body].kind == AstKind.Block {
            write_block_stmts(db, st, ec, body, add_i32(depth, 1), out);
        } else {
            write_stmt(db, st, ec, body, add_i32(depth, 1), out);
        }
        first = false;
        arm = db.nodes[arm].next;
    }
}

fn is_pos_int_lit_node(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len && db.nodes[node_id].kind == AstKind.IntLit else {
        return false;
    }
    let raw = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    var nonzero = false;
    for b in raw {
        if b == '-' { return false; }
        if b >= '1' && b <= '9' { nonzero = true; }
    }
    return nonzero;
}

fn is_pos_inc_of(db: const CompilerDb&, stmt_id: i32, var_name: const u8[:]) -> bool {
    guard stmt_id >= 0 && stmt_id < db.nodes.len && db.nodes[stmt_id].kind == AstKind.AssignStmt else {
        return false;
    }
    let lhs = trim_ascii_ws(text_of(db, db.nodes[stmt_id].span));
    guard lhs == var_name else { return false; }
    let op = db.nodes[stmt_id].op_tok;
    if op == TOK_INC { return true; }
    let rhs = db.nodes[stmt_id].first;
    if op == TOK_PLUSEQ { return is_pos_int_lit_node(db, rhs); }
    if op == TOK_ASSIGN && rhs >= 0 && db.nodes[rhs].kind == AstKind.BinaryExpr && db.nodes[rhs].op_tok == TOK_PLUS {
        let l = db.nodes[rhs].first;
        let r = if l >= 0 { db.nodes[l].next } else { -1 };
        return l >= 0 && db.nodes[l].kind == AstKind.Ident && trim_ascii_ws(text_of(db, db.nodes[l].span)) == var_name
            && is_pos_int_lit_node(db, r);
    }
    return false;
}

recursive fn body_advances_var(db: const CompilerDb&, node_id: i32, var_name: const u8[:]) -> bool, bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false, true; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.WhileStmt || k == AstKind.ForStmt || k == AstKind.LoopStmt {
        return false, true;
    }
    if k == AstKind.AssignStmt {
        if trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == var_name {
            if is_pos_inc_of(db, node_id, var_name) { return true, true; }
            return false, false;
        }
        return false, true;
    }
    if k == AstKind.ReturnStmt || k == AstKind.BreakStmt {
        return true, true;
    }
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
    if k == AstKind.Block {
        var did_inc = false;
        var cur = db.nodes[node_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            if db.nodes[cur].kind == AstKind.ContinueStmt && !did_inc {
                return false, false;
            }
            let ca, cok = body_advances_var(db, cur, var_name);
            if !cok { return false, false; }
            if ca { did_inc = true; }
            cur = db.nodes[cur].next;
        }
        return did_inc, true;
    }
    return false, true;
}

fn match_bounded_while(db: const CompilerDb&, cond_n: i32, body_n: i32) -> i32, i32, bool, bool {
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
    let vname = trim_ascii_ws(text_of(db, db.nodes[var_n].span));
    let adv, ok = body_advances_var(db, body_n, vname);
    guard adv && ok else { return -1, -1, false, false; }
    return var_n, hi_n, op == TOK_LE, true;
}

recursive fn write_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    ec:      EmitCtx&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.LetDecl { write_let_stmt(db, st, ec, node_id, depth, out); return; }
    if k == AstKind.AssignStmt { write_assign_stmt(db, st, ec, node_id, depth, out); return; }
    if k == AstKind.ReturnStmt { write_return_stmt(db, st, ec, node_id, depth, out); return; }
    if k == AstKind.IfStmt { write_if_stmt(db, st, ec, node_id, depth, out); return; }
    if k == AstKind.MatchStmt { write_match_stmt(db, st, ec, node_id, depth, out); return; }
    if k == AstKind.ForStmt { write_for_stmt(db, st, ec, node_id, depth, out); return; }
    if k == AstKind.GuardStmt {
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
        write_block_stmts(db, st, ec, else_n, add_i32(depth, 1), out);
        return;
    }
    if k == AstKind.WhileStmt {
        let cond_n = db.nodes[node_id].first;
        let body_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        if st.bounded_loops {
            let var_n, hi_n, is_le, ok_b = match_bounded_while(db, cond_n, body_n);
            if ok_b {
                {
                    var vb: u8[>..]  = [];
                    var hb: u8[>..]  = [];
                    var kn: u8[..64] = [];
                    write_tmp_name(ec, kn);
                    write_inline_expr(db, st, var_n, vb, false);
                    write_inline_expr(db, st, hi_n, hb, false);
                    write_indent(out, depth);
                    out.append("for ");
                    out.append(kn[..]);
                    out.append(" in [0 : Hiss.rangeCount (");
                    out.append(vb[..]);
                    out.append(") (");
                    out.append(hb[..]);
                    out.append(if is_le { " + 1)] do\n" } else { ")] do\n" });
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
                write_block_stmts(db, st, ec, body_n, add_i32(depth, 1), out);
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
            write_block_stmts(db, st, ec, body_n, add_i32(depth, 1), out);
            return;
        }
        write_indent(out, depth);
        out.append("while ");
        write_inline_expr(db, st, cond_n, out, false);
        out.append(" do\n");
        write_block_stmts(db, st, ec, body_n, add_i32(depth, 1), out);
        return;
    }
    if k == AstKind.LoopStmt {
        write_indent(out, depth);
        out.append("repeat\n");
        write_block_stmts(db, st, ec, db.nodes[node_id].first, add_i32(depth, 1), out);
        return;
    }
    if k == AstKind.DeferStmt {
        if ec.defer_nodes.len < ec.defer_nodes.cap {
            ec.defer_nodes.push(db.nodes[node_id].first);
        }
        return;
    }
    if k == AstKind.BreakStmt { write_indent(out, depth); out.append("break\n"); return; }
    if k == AstKind.ContinueStmt { write_indent(out, depth); out.append("continue\n"); return; }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        write_call_stmt(db, st, ec, node_id, depth, out);
    }
}

recursive fn write_block_stmts(
    db:       const CompilerDb&,
    st:       const AnalysisState&,
    ec:       EmitCtx&,
    block_id: i32,
    depth:    i32,
    out:      u8[>..]&,
) {
    guard block_id >= 0 && block_id < db.nodes.len else {
        write_indent(out, depth);
        out.append("pure ()\n");
        return;
    }
    var cur = db.nodes[block_id].first;
    if cur < 0 {
        write_indent(out, depth);
        out.append("pure ()\n");
        return;
    }
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        write_stmt(db, st, ec, cur, depth, out);
        cur = db.nodes[cur].next;
    }
}

fn write_ret_tuple_type(db: const CompilerDb&, plan: const FnPlan, out: u8[>..]&) -> i32 {
    var total: i32 = 0;
    if !plan.ret_is_void {
        let raw = trim_ascii_ws(text_of(db, db.nodes[plan.fn_node].aux_span));
        var rest = raw;
        for step in 16 {
            let part, tail, has_comma = split_at_str(rest, ",");
            if total > 0 { out.append(" × "); }
            write_lean_type(part, out);
            total = inc_i32(total);
            if !has_comma { break; }
            rest = tail;
        }
    }
    var child = db.nodes[plan.fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            let raw_t = text_of(db, db.nodes[child].aux_span);
            let td = parse_type_desc(db, raw_t);
            if is_mut_ref_param(td) {
                if total > 0 { out.append(" × "); }
                write_lean_type(raw_t, out);
                total = inc_i32(total);
            }
        }
        child = db.nodes[child].next;
    }
    if total == 0 { out.append("Unit"); }
    return total;
}

fn write_fn_def(
    db:   const CompilerDb&,
    st:   const AnalysisState&,
    plan: const FnPlan,
    out:  u8[>..]&,
) -> bool {
    var ec = EmitCtx {
        tmp_counter:   0,
        ret_is_void:   plan.ret_is_void,
        ret_count:     plan.ret_count,
        mut_ref_count: plan.mut_ref_count,
        in_abort_fn:   plan.may_abort,
        ..
    };
    out.append("def ");
    if plan.mangle_arity {
        let p_name = trim_ascii_ws(text_of(db, db.nodes[plan.fn_node].span));
        var abuf: u8[..128] = [];
        copy_bounded_str(abuf, strip_ns_prefix(p_name));
        if abuf.len < abuf.cap { abuf.push('_'); }
        let arity = count_fn_params(db, plan.fn_node);
        var rev: u8[..16] = [];
        if arity == 0 {
            if abuf.len < abuf.cap { abuf.push('0'); }
        } else {
            var n = arity;
            for step in 12 {
                guard n > 0 else { break; }
                rev.push('0' + ((n % 10) as u8));
                n = n / 10;
            }
            for step in rev.len {
                let ch = rev[sub_i64(dec_i64(rev.len), step)];
                if abuf.len < abuf.cap { abuf.push(ch); }
            }
        }
        out.append(abuf[..]);
    } else {
        write_lean_ident(out, text_of(db, db.nodes[plan.fn_node].span));
    }
    var child = db.nodes[plan.fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            let pname = trim_ascii_ws(text_of(db, db.nodes[child].span));
            let raw_t = text_of(db, db.nodes[child].aux_span);
            let td = parse_type_desc(db, raw_t);
            if is_mut_ref_param(td) {
                var nb: u8[..64] = [];
                copy_bounded_str(nb, pname);
                ec.mut_ref_names.push(nb);
            }
            out.append(" (");
            write_lean_ident(out, pname);
            out.append(" : ");
            write_lean_type(raw_t, out);
            out.append(")");
        }
        child = db.nodes[child].next;
    }
    out.append(" : ");
    let total_outs = add_i32(plan.ret_count, plan.mut_ref_count);
    var ret_buf: u8[>..] = [];
    write_ret_tuple_type(db, plan, ret_buf);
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
    for i in ec.mut_ref_names.len {
        out.append("  let mut ");
        write_lean_ident(out, ec.mut_ref_names[i][..]);
        out.append(" := ");
        write_lean_ident(out, ec.mut_ref_names[i][..]);
        out.append("\n");
    }
    if plan.ret_is_void {
        if plan.body_node >= 0 && db.nodes[plan.body_node].first >= 0 {
            write_block_stmts(db, st, ec, plan.body_node, 1, out);
        }
        if ec.defer_nodes.len > 0 {
            ec.in_defer = true;
            let dc = ec.defer_nodes.len;
            for step in dc {
                let di = sub_i64(dec_i64(dc), step);
                write_block_stmts(db, st, ec, ec.defer_nodes[di], 1, out);
            }
            ec.in_defer = false;
        }
        if ec.mut_ref_names.len == 0 {
            out.append("  pure ()\n");
        } else if ec.mut_ref_names.len == 1 {
            out.append("  return ");
            write_lean_ident(out, ec.mut_ref_names[0][..]);
            out.append("\n");
        } else {
            out.append("  return (");
            for i in ec.mut_ref_names.len {
                if i > 0 { out.append(", "); }
                write_lean_ident(out, ec.mut_ref_names[i][..]);
            }
            out.append(")\n");
        }
        return !ec.buf_overflow;
    }
    write_block_stmts(db, st, ec, plan.body_node, 1, out);
    if plan.body_node >= 0 && plan.body_node < db.nodes.len {
        let last_st = db.nodes[plan.body_node].last;
        if last_st >= 0 && last_st < db.nodes.len && db.nodes[last_st].kind == AstKind.LoopStmt {
            out.append("  -- unreachable: Goose loop never falls through\n");
            out.append("  return default\n");
        }
    }
    return !ec.buf_overflow;
}

fn write_type_decl(db: const CompilerDb&, st: const AnalysisState&, sym_id: i32, out: u8[>..]&) {
    guard sym_id >= 0 && sym_id < db.symbols.len else { return; }
    let sym = db.symbols[sym_id];
    let node_id = sym.decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let name = trim_ascii_ws(text_of(db, sym.name_span));
    if sym.kind == SymKind.EnumSym {
        out.append("inductive ");
        write_lean_ident(out, name);
        out.append(" where\n");
        var v = db.nodes[node_id].first;
        for step in db.nodes.len {
            guard v >= 0 && v < db.nodes.len else { break; }
            out.append("  | ");
            write_lean_ident(out, text_of(db, db.nodes[v].span));
            out.append("\n");
            v = db.nodes[v].next;
        }
        out.append("  deriving DecidableEq, Repr, Inhabited\n\n");
        return;
    }
    if sym.kind == SymKind.StructSym {
        out.append("structure ");
        write_lean_ident(out, name);
        out.append(" where\n");
        var f = db.nodes[node_id].first;
        for step in db.nodes.len {
            guard f >= 0 && f < db.nodes.len else { break; }
            if db.nodes[f].kind == AstKind.FieldDecl {
                out.append("  ");
                write_lean_ident(out, text_of(db, db.nodes[f].span));
                out.append(" : ");
                write_lean_type(text_of(db, db.nodes[f].aux_span), out);
                let def_n = db.nodes[f].first;
                if def_n >= 0 {
                    out.append(" := ");
                    write_inline_expr(db, st, def_n, out, false);
                }
                out.append("\n");
            }
            f = db.nodes[f].next;
        }
        out.append("  deriving DecidableEq, Repr, Inhabited\n\n");
    }
}

fn write_const_decl(db: const CompilerDb&, st: const AnalysisState&, sym_id: i32, out: u8[>..]&) {
    guard sym_id >= 0 && sym_id < db.symbols.len else { return; }
    let sym = db.symbols[sym_id];
    let node_id = sym.decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let rhs = db.nodes[node_id].first;
    guard rhs >= 0 else { return; }
    let raw_ty = trim_ascii_ws(text_of(db, sym.type_span));
    if db.nodes[rhs].kind == AstKind.ArrayLit && raw_ty.len > 0 && (db.nodes[rhs].flags & ARRAY_LIT_FLAG_REPEAT) == 0 {
        let arr_raw = trim_ascii_ws(text_of(db, db.nodes[rhs].span));
        if count_array_elems(arr_raw) > 256 {
            write_chunked_array_const(text_of(db, sym.name_span), raw_ty, arr_raw, out);
            return;
        }
    }
    out.append("def ");
    write_lean_ident(out, text_of(db, sym.name_span));
    out.append(" : ");
    if raw_ty.len > 0 { write_lean_type(raw_ty, out); } else { out.append("Int64"); }
    out.append(" := ");
    write_inline_expr(db, st, rhs, out, false);
    out.append("\n\n");
}

fn write_skip_entry(db: const CompilerDb&, plan: const FnPlan, out: u8[>..]&, diags: u8[>..]&) {
    let fname = trim_ascii_ws(text_of(db, db.nodes[plan.fn_node].span));
    let fpath = file_path_of(db, plan.file_id);
    out.append("-- hiss: skipped ");
    out.append(fname);
    out.append(": unsupported ");
    out.append(plan.skip_reason[..]);
    out.append(" (");
    out.append(fpath);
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

fn emit_lean_module(
    db:          const CompilerDb&,
    st:          const AnalysisState&,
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
    out.append(path);
    out.append(". Do not edit.\n");
    var any_skipped = false;
    for i in st.plans.len {
        if st.plans[i].selected && st.plans[i].skipped {
            any_skipped = true;
            write_skip_entry(db, st.plans[i], out, diags);
        }
    }
    out.append("import Hiss\n");
    out.append("open Hiss\n");
    out.append("namespace ");
    var ns_buf: u8[>..] = [];
    write_lean_namespace(db, path, ns_override, ns_buf);
    out.append(ns_buf[..]);
    out.append("\n\n");
    for ci in st.used_consts.len {
        if !is_const_array_sym(db, st.used_consts[ci]) {
            write_const_decl(db, st, st.used_consts[ci], out);
        }
    }
    for ti in st.used_types.len {
        write_type_decl(db, st, st.used_types[ti], out);
    }
    for ci in st.used_consts.len {
        if is_const_array_sym(db, st.used_consts[ci]) {
            write_const_decl(db, st, st.used_consts[ci], out);
        }
    }
    var fn_buf: u8[>..] = [];
    for ti in st.topo.len {
        let p = st.plans[st.topo[ti]];
        fn_buf.clear();
        if write_fn_def(db, st, p, fn_buf) {
            out.append(fn_buf[..]);
            out.append("\n");
        } else {
            any_skipped = true;
            var ov = p;
            copy_bounded_str(ov.skip_reason, "expression exceeds lowering buffer");
            ov.skip_line = db.nodes[p.fn_node].span.line;
            ov.skip_col = db.nodes[p.fn_node].span.col;
            write_skip_entry(db, ov, out, diags);
        }
    }
    out.append("end ");
    out.append(ns_buf[..]);
    out.append("\n");
    return !any_skipped;
}
