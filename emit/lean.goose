// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Lean 4 emitter for the Phase 0 scalar Goose subset.

import std;
import model.db;
import sema.aborts;
import .lean_fmt;

fn is_abort_callee(db: const CompilerDb&, st: const AnalysisState&, name: const u8[:]) -> bool {
    let idx = find_plan_by_name(db, st, name);
    guard idx >= 0 && idx < st.plans.len else { return false; }
    return st.plans[idx].may_abort;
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
    write_lean_ident(out, text_of(db, sp));
}

recursive fn write_lean_call(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
    paren:   bool,
) {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let is_assert = name == "assert" && db.nodes[node_id].kind == AstKind.CallExpr;
    let monadic = !is_assert && is_abort_callee(db, st, name);
    if monadic {
        out.append("(← ");
    } else if paren {
        out.append("(");
    }
    if is_assert {
        out.append("Hiss.assert");
    } else {
        write_lean_ident(out, name);
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        out.append(" ");
        write_lean_expr(db, st, child, out, true);
        child = db.nodes[child].next;
    }
    if monadic || paren {
        out.append(")");
    }
}

recursive fn write_lean_bin(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
    paren:   bool,
) {
    let op = db.nodes[node_id].op_tok;
    let lhs = db.nodes[node_id].first;
    let rhs = if lhs >= 0 { db.nodes[lhs].next } else { -1 };
    if op == TOK_DIV || op == TOK_MOD {
        out.append("(← ");
        out.append(if op == TOK_DIV { "Hiss.div " } else { "Hiss.emod " });
        write_lean_expr(db, st, lhs, out, true);
        out.append(" ");
        write_lean_expr(db, st, rhs, out, true);
        out.append(")");
        return;
    }
    if op == TOK_SHL || op == TOK_SHR {
        if paren { out.append("("); }
        out.append(if op == TOK_SHL { "Hiss.shl " } else { "Hiss.shr " });
        write_lean_expr(db, st, lhs, out, true);
        out.append(" ");
        write_lean_expr(db, st, rhs, out, true);
        if paren { out.append(")"); }
        return;
    }
    if paren { out.append("("); }
    write_lean_expr(db, st, lhs, out, true);
    write_lean_bin_op(out, op);
    write_lean_expr(db, st, rhs, out, true);
    if paren { out.append(")"); }
}

recursive fn write_lean_expr(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    out:     u8[>..]&,
    paren:   bool,
) {
    guard node_id >= 0 && node_id < db.nodes.len else {
        out.append("0");
        return;
    }
    let k = db.nodes[node_id].kind;
    if k == AstKind.BinaryExpr {
        write_lean_bin(db, st, node_id, out, paren);
        return;
    }
    if k == AstKind.UnaryExpr {
        let op = db.nodes[node_id].op_tok;
        if paren { out.append("("); }
        if op == TOK_MINUS { out.append("-"); }
        else if op == TOK_BANG { out.append("!"); }
        else { out.append("~~~"); }
        write_lean_expr(db, st, db.nodes[node_id].first, out, true);
        if paren { out.append(")"); }
        return;
    }
    if k == AstKind.CastExpr {
        out.append("(Hiss.cast ");
        write_lean_expr(db, st, db.nodes[node_id].first, out, true);
        out.append(" : ");
        out.append(lean_val_type(db.nodes[node_id].val_type));
        out.append(")");
        return;
    }
    if k == AstKind.IfExpr {
        let cond_n = db.nodes[node_id].first;
        let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
        out.append("(if ");
        write_lean_expr(db, st, cond_n, out, false);
        out.append(" then ");
        write_lean_expr(db, st, then_n, out, false);
        out.append(" else ");
        write_lean_expr(db, st, else_n, out, false);
        out.append(")");
        return;
    }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        write_lean_call(db, st, node_id, out, paren);
        return;
    }
    write_expr_atom(db, node_id, out);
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

fn write_let_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    write_indent(out, depth);
    out.append(if db.nodes[node_id].op_tok == TOK_VAR { "let mut " } else { "let " });
    write_let_lhs(out, text_of(db, db.nodes[node_id].span));
    let vt = db.nodes[node_id].val_type;
    if vt != ValType.Unknown {
        out.append(" : ");
        out.append(lean_val_type(vt));
    }
    out.append(" := ");
    write_lean_expr(db, st, db.nodes[node_id].first, out, false);
    out.append("\n");
}

fn write_assign_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    let lhs = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let op = db.nodes[node_id].op_tok;
    let rhs = db.nodes[node_id].first;
    write_indent(out, depth);
    write_lean_ident(out, lhs);
    out.append(" := ");
    if op == TOK_ASSIGN {
        write_lean_expr(db, st, rhs, out, false);
        out.append("\n");
        return;
    }
    let bin_op = compound_to_bin_op(op);
    if bin_op == TOK_DIV || bin_op == TOK_MOD {
        out.append("(← ");
        out.append(if bin_op == TOK_DIV { "Hiss.div " } else { "Hiss.emod " });
        write_lean_ident(out, lhs);
        out.append(" ");
        write_lean_expr(db, st, rhs, out, true);
        out.append(")\n");
        return;
    }
    if bin_op == TOK_SHL || bin_op == TOK_SHR {
        out.append(if bin_op == TOK_SHL { "Hiss.shl " } else { "Hiss.shr " });
        write_lean_ident(out, lhs);
        out.append(" ");
        write_lean_expr(db, st, rhs, out, true);
        out.append("\n");
        return;
    }
    write_lean_ident(out, lhs);
    write_lean_bin_op(out, bin_op);
    if op == TOK_INC || op == TOK_DEC {
        out.append("1\n");
    } else {
        write_lean_expr(db, st, rhs, out, true);
        out.append("\n");
    }
}

fn write_return_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    write_indent(out, depth);
    let c0 = db.nodes[node_id].first;
    if c0 < 0 {
        out.append("return ()\n");
        return;
    }
    let cnt = child_count(db, node_id);
    if cnt == 1 {
        out.append("return ");
        write_lean_expr(db, st, c0, out, false);
        out.append("\n");
        return;
    }
    out.append("return (");
    var cur = c0;
    var first = true;
    for step in cnt {
        if !first { out.append(", "); }
        write_lean_expr(db, st, cur, out, false);
        first = false;
        cur = db.nodes[cur].next;
    }
    out.append(")\n");
}

recursive fn write_if_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    depth:   i32,
    is_elif: bool,
    out:     u8[>..]&,
) {
    let cond_n = db.nodes[node_id].first;
    let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
    if !is_elif {
        write_indent(out, depth);
    }
    out.append("if ");
    write_lean_expr(db, st, cond_n, out, false);
    out.append(" then\n");
    write_block_stmts(db, st, then_n, add_i32(depth, 1), out);
    if else_n >= 0 {
        write_indent(out, depth);
        if db.nodes[else_n].kind == AstKind.IfStmt {
            out.append("else ");
            write_if_stmt(db, st, else_n, depth, true, out);
        } else {
            out.append("else\n");
            write_block_stmts(db, st, else_n, add_i32(depth, 1), out);
        }
    }
}

recursive fn write_stmt(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    depth:   i32,
    out:     u8[>..]&,
) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.LetDecl { write_let_stmt(db, st, node_id, depth, out); return; }
    if k == AstKind.AssignStmt { write_assign_stmt(db, st, node_id, depth, out); return; }
    if k == AstKind.ReturnStmt { write_return_stmt(db, st, node_id, depth, out); return; }
    if k == AstKind.IfStmt { write_if_stmt(db, st, node_id, depth, false, out); return; }
    if k == AstKind.GuardStmt {
        let cond_n = db.nodes[node_id].first;
        let else_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        write_indent(out, depth);
        out.append("if !(");
        write_lean_expr(db, st, cond_n, out, false);
        out.append(") then\n");
        write_block_stmts(db, st, else_n, add_i32(depth, 1), out);
        return;
    }
    if k == AstKind.WhileStmt {
        let cond_n = db.nodes[node_id].first;
        let body_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        write_indent(out, depth);
        out.append("while ");
        write_lean_expr(db, st, cond_n, out, false);
        out.append(" do\n");
        write_block_stmts(db, st, body_n, add_i32(depth, 1), out);
        return;
    }
    if k == AstKind.LoopStmt {
        write_indent(out, depth);
        out.append("repeat\n");
        write_block_stmts(db, st, db.nodes[node_id].first, add_i32(depth, 1), out);
        return;
    }
    if k == AstKind.BreakStmt { write_indent(out, depth); out.append("break\n"); return; }
    if k == AstKind.ContinueStmt { write_indent(out, depth); out.append("continue\n"); return; }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        write_indent(out, depth);
        let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
        if name == "assert" && k == AstKind.CallExpr {
            out.append("Hiss.assert ");
            write_lean_expr(db, st, db.nodes[node_id].first, out, true);
            out.append("\n");
            return;
        }
        let monadic = is_abort_callee(db, st, name);
        out.append(if monadic { "let _ ← " } else { "let _ := " });
        write_lean_ident(out, name);
        var child = db.nodes[node_id].first;
        for step in db.nodes.len {
            guard child >= 0 && child < db.nodes.len else { break; }
            out.append(" ");
            write_lean_expr(db, st, child, out, true);
            child = db.nodes[child].next;
        }
        out.append("\n");
    }
}

recursive fn write_block_stmts(
    db:       const CompilerDb&,
    st:       const AnalysisState&,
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
        write_stmt(db, st, cur, depth, out);
        cur = db.nodes[cur].next;
    }
}

fn write_ret_type(db: const CompilerDb&, plan: const FnPlan, out: u8[>..]&) {
    if plan.ret_is_void {
        out.append("Unit");
        return;
    }
    let raw = trim_ascii_ws(text_of(db, db.nodes[plan.fn_node].aux_span));
    var rest = raw;
    var first = true;
    for step in 16 {
        let part, tail, has_comma = split_at_str(rest, ",");
        if !first { out.append(" × "); }
        out.append(lean_scalar_type(part));
        first = false;
        if !has_comma { break; }
        rest = tail;
    }
}

fn write_fn_def(
    db:   const CompilerDb&,
    st:   const AnalysisState&,
    plan: const FnPlan,
    out:  u8[>..]&,
) {
    out.append("def ");
    write_lean_ident(out, text_of(db, db.nodes[plan.fn_node].span));
    var child = db.nodes[plan.fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            out.append(" (");
            write_lean_ident(out, text_of(db, db.nodes[child].span));
            out.append(" : ");
            out.append(lean_scalar_type(text_of(db, db.nodes[child].aux_span)));
            out.append(")");
        }
        child = db.nodes[child].next;
    }
    out.append(" : ");
    if plan.may_abort {
        out.append("Res ");
        if plan.ret_multi { out.append("("); }
        write_ret_type(db, plan, out);
        if plan.ret_multi { out.append(")"); }
        out.append(" := do\n");
    } else {
        write_ret_type(db, plan, out);
        out.append(" := Id.run do\n");
    }
    if plan.ret_is_void {
        if plan.body_node >= 0 && db.nodes[plan.body_node].first >= 0 {
            write_block_stmts(db, st, plan.body_node, 1, out);
        }
        out.append("  pure ()\n");
        return;
    }
    write_block_stmts(db, st, plan.body_node, 1, out);
    if plan.body_node >= 0 && plan.body_node < db.nodes.len {
        let last_st = db.nodes[plan.body_node].last;
        if last_st >= 0 && last_st < db.nodes.len && db.nodes[last_st].kind == AstKind.LoopStmt {
            out.append("  -- unreachable: Goose loop never falls through\n");
            out.append("  return default\n");
        }
    }
}

fn write_skip_entry(
    db:    const CompilerDb&,
    plan:  const FnPlan,
    out:   u8[>..]&,
    diags: u8[>..]&,
) {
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
        if st.plans[i].skipped {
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
    out.append("\n");
    for ti in st.topo.len {
        let idx = st.topo[ti];
        out.append("\n");
        write_fn_def(db, st, st.plans[idx], out);
    }
    out.append("\nend ");
    out.append(ns_buf[..]);
    out.append("\n");
    return !any_skipped;
}
