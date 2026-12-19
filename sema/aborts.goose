// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Function validation, call-graph cycle detection, may-abort effect fixpoint,
// and topological ordering for the Phase 0 scalar Goose-to-Lean translator.

import std;
import model.db;
import config.loader;

struct FnPlan {
    fn_node:      i32       = -1,
    fn_sym:       i32       = -1,
    file_id:      i32       = -1,
    body_node:    i32       = -1,
    param_start:  i32       = 0,
    param_count:  i32       = 0,
    ret_is_void:  bool      = false,
    ret_multi:    bool      = false,
    may_abort:    bool      = false,
    skipped:      bool      = false,
    skip_reason:  u8[..160] = [],
    skip_line:    i32       = 0,
    skip_col:     i32       = 0,
    visit_state:  u8        = 0,
    topo_order:   i32       = -1,
    callee_start: i32       = 0,
    callee_count: i32       = 0,
    cond_start:   i32       = 0,
    cond_count:   i32       = 0,
}

struct AnalysisState {
    plans:        FnPlan[>..]&,
    callees:      i32[>..]&,
    cond_callees: i32[>..]&,
    topo:         i32[>..]&,
}

fn is_scalar_val_type(vt: ValType) -> bool {
    return match vt {
        Bool => true,
        U8 => true,
        U16 => true,
        U32 => true,
        U64 => true,
        I8 => true,
        I16 => true,
        I32 => true,
        I64 => true,
        _ => false,
    };
}

fn is_scalar_type_text(raw: const u8[:]) -> bool {
    let t = trim_ascii_ws(raw);
    guard t.len > 0 else { return false; }
    if slice_find(t, "&") >= 0 || slice_find(t, "?") >= 0 || slice_find(t, "[") >= 0 {
        return false;
    }
    if slice_starts_with(t, "const ") {
        return false;
    }
    let vt = primitive_val_type(t);
    return is_scalar_val_type(vt);
}

fn mark_skip(plan: FnPlan&, reason: const u8[:], sp: Span) {
    if plan.skipped { return; }
    plan.skipped = true;
    copy_bounded_str(plan.skip_reason, reason);
    plan.skip_line = sp.line;
    plan.skip_col = sp.col;
}

fn mark_skip_callee(plan: FnPlan&, prefix: const u8[:], name: const u8[:], sp: Span) {
    if plan.skipped { return; }
    var buf: u8[..160] = [];
    copy_bounded_str(buf, prefix);
    for b in name {
        if buf.len < buf.cap { buf.push(b); }
    }
    plan.skipped = true;
    copy_bounded_str(plan.skip_reason, buf[..]);
    plan.skip_line = sp.line;
    plan.skip_col = sp.col;
}

fn check_return_types(db: const CompilerDb&, plan: FnPlan&) -> bool {
    let ret_sp = db.nodes[plan.fn_node].aux_span;
    let raw = trim_ascii_ws(text_of(db, ret_sp));
    if raw.len == 0 || raw == "void" {
        plan.ret_is_void = true;
        plan.ret_multi = false;
        return true;
    }
    var rest = raw;
    var count: i32 = 0;
    for step in 16 {
        let part, tail, has_comma = split_at_str(rest, ",");
        if !is_scalar_type_text(part) {
            mark_skip(plan, "non-scalar return type", ret_sp);
            return false;
        }
        count = inc_i32(count);
        if !has_comma { break; }
        rest = tail;
    }
    plan.ret_is_void = false;
    plan.ret_multi = count > 1;
    return true;
}

fn check_fn_header(db: const CompilerDb&, plan: FnPlan&) -> bool {
    let flags = db.nodes[plan.fn_node].flags;
    let sp = db.nodes[plan.fn_node].span;
    if (flags & FN_FLAG_EXTERN) != 0 {
        mark_skip(plan, "extern fn", sp);
        return false;
    }
    if (flags & FN_FLAG_GENERIC) != 0 {
        mark_skip(plan, "generic fn", sp);
        return false;
    }
    if (flags & FN_FLAG_RECURSIVE) != 0 {
        mark_skip(plan, "recursive fn", sp);
        return false;
    }
    var child = db.nodes[plan.fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        let ck = db.nodes[child].kind;
        if ck == AstKind.ParamDecl {
            let ty_text = text_of(db, db.nodes[child].aux_span);
            if trim_ascii_ws(ty_text).len == 0 {
                mark_skip(plan, "untyped parameter", db.nodes[child].span);
                return false;
            }
            if !is_scalar_type_text(ty_text) {
                mark_skip(plan, "non-scalar parameter type", db.nodes[child].span);
                return false;
            }
        } else if ck == AstKind.Block {
            plan.body_node = child;
        }
        child = db.nodes[child].next;
    }
    return check_return_types(db, plan);
}

fn find_plan_by_name(db: const CompilerDb&, st: const AnalysisState&, name: const u8[:]) -> i32 {
    for i in st.plans.len {
        let p_node = st.plans[i].fn_node;
        if trim_ascii_ws(text_of(db, db.nodes[p_node].span)) == name {
            return i as i32;
        }
    }
    return -1;
}

fn is_abort_bin_op(op: u8) -> bool {
    return op == TOK_DIV || op == TOK_MOD;
}

fn is_abort_assign_op(op: u8) -> bool {
    return op == TOK_DIVEQ || op == TOK_MODEQ;
}

fn is_supported_bin_op(op: u8) -> bool {
    if op == TOK_PLUS || op == TOK_MINUS || op == TOK_MUL || op == TOK_DIV || op == TOK_MOD {
        return true;
    }
    if op == TOK_EQ || op == TOK_NE || op == TOK_LT || op == TOK_LE || op == TOK_GT || op == TOK_GE {
        return true;
    }
    if op == TOK_ANDAND || op == TOK_OROR { return true; }
    if op == TOK_AMP || op == TOK_PIPE || op == TOK_CARET { return true; }
    return op == TOK_SHL || op == TOK_SHR;
}

fn check_call_node(
    db:       const CompilerDb&,
    st:       AnalysisState&,
    plan_idx: i32,
    node_id:  i32,
    in_cond:  bool,
) {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let sp = db.nodes[node_id].span;
    if name == "assert" && db.nodes[node_id].kind == AstKind.CallExpr {
        if in_cond {
            mark_skip(st.plans[plan_idx], "aborting operand under short-circuit or conditional", sp);
            return;
        }
        st.plans[plan_idx].may_abort = true;
        return;
    }
    let callee_idx = find_plan_by_name(db, st, name);
    if callee_idx < 0 {
        mark_skip_callee(st.plans[plan_idx], "call to unknown or stdlib fn ", name, sp);
        return;
    }
    st.callees.push(callee_idx);
    if in_cond {
        st.cond_callees.push(callee_idx);
    }
}

fn check_unsupported_kind(db: const CompilerDb&, plan: FnPlan&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    let sp = db.nodes[node_id].span;
    if k == AstKind.StructLit { mark_skip(plan, "struct literal", sp); return true; }
    if k == AstKind.FieldExpr { mark_skip(plan, "field access", sp); return true; }
    if k == AstKind.IndexExpr { mark_skip(plan, "array indexing", sp); return true; }
    if k == AstKind.SliceExpr { mark_skip(plan, "slice expression", sp); return true; }
    if k == AstKind.ForStmt { mark_skip(plan, "for loop", sp); return true; }
    if k == AstKind.MatchStmt { mark_skip(plan, "match statement", sp); return true; }
    if k == AstKind.DeferStmt { mark_skip(plan, "defer statement", sp); return true; }
    if k == AstKind.UnresolvedHazard { mark_skip(plan, "unrecognized syntax", sp); return true; }
    return false;
}

fn check_stmt_constraints(db: const CompilerDb&, plan: FnPlan&, node_id: i32, in_cond: bool) -> bool {
    let k = db.nodes[node_id].kind;
    let sp = db.nodes[node_id].span;
    if k == AstKind.ReturnStmt && (db.nodes[node_id].flags & RET_FLAG_FROM) != 0 {
        mark_skip(plan, "return from", sp);
        return false;
    }
    if k == AstKind.LetDecl {
        if db.nodes[node_id].op_tok == TOK_REBIND {
            mark_skip(plan, "reference rebind .=", sp);
            return false;
        }
        let vt = db.nodes[node_id].val_type;
        if vt != ValType.Unknown && !is_scalar_val_type(vt) {
            mark_skip(plan, "non-scalar local type", sp);
            return false;
        }
    }
    if k == AstKind.AssignStmt {
        if db.nodes[node_id].op_tok == TOK_REBIND {
            mark_skip(plan, "reference rebind .=", sp);
            return false;
        }
        if is_abort_assign_op(db.nodes[node_id].op_tok) {
            plan.may_abort = true;
        }
    }
    if k == AstKind.CastExpr && !is_scalar_val_type(db.nodes[node_id].val_type) {
        mark_skip(plan, "non-scalar cast target", sp);
        return false;
    }
    if k == AstKind.BinaryExpr {
        let op = db.nodes[node_id].op_tok;
        if !is_supported_bin_op(op) {
            mark_skip(plan, "unsupported binary operator", sp);
            return false;
        }
        if is_abort_bin_op(op) {
            if in_cond {
                mark_skip(plan, "aborting operand under short-circuit or conditional", sp);
                return false;
            }
            plan.may_abort = true;
        }
    }
    if k == AstKind.Ident {
        let txt = trim_ascii_ws(text_of(db, sp));
        if txt.len > 0 && txt[0] == '"' {
            mark_skip(plan, "string literal", sp);
            return false;
        }
    }
    return true;
}

recursive fn walk_body_node(
    db:       const CompilerDb&,
    st:       AnalysisState&,
    plan_idx: i32,
    node_id:  i32,
    in_cond:  bool,
) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    guard !st.plans[plan_idx].skipped else { return; }
    if check_unsupported_kind(db, st.plans[plan_idx], node_id) { return; }
    if !check_stmt_constraints(db, st.plans[plan_idx], node_id, in_cond) { return; }

    let k = db.nodes[node_id].kind;
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        check_call_node(db, st, plan_idx, node_id, in_cond);
    }
    let child_cond = if k == AstKind.BinaryExpr {
        let op = db.nodes[node_id].op_tok;
        in_cond || op == TOK_ANDAND || op == TOK_OROR
    } else if k == AstKind.IfExpr {
        true
    } else {
        in_cond
    };
    if k == AstKind.WhileStmt {
        let cond_n = db.nodes[node_id].first;
        let body_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        walk_body_node(db, st, plan_idx, cond_n, true);
        walk_body_node(db, st, plan_idx, body_n, in_cond);
        return;
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        let next_c = db.nodes[child].next;
        walk_body_node(db, st, plan_idx, child, child_cond);
        child = next_c;
    }
}

fn collect_target_fns(db: const CompilerDb&, st: AnalysisState&) {
    for fi in db.files.len {
        if !db.files[fi].is_target { continue; }
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            if db.nodes[cur].kind == AstKind.FnDecl {
                st.plans.push(FnPlan {
                    fn_node: cur,
                    fn_sym:  db.nodes[cur].ref_sym,
                    file_id: fi as i32,
                    ..
                });
            }
            cur = db.nodes[cur].next;
        }
    }
}

fn mark_overloads(db: const CompilerDb&, st: AnalysisState&) {
    for i in st.plans.len {
        let ni = trim_ascii_ws(text_of(db, db.nodes[st.plans[i].fn_node].span));
        for j in st.plans.len {
            if i == j { continue; }
            let nj = trim_ascii_ws(text_of(db, db.nodes[st.plans[j].fn_node].span));
            if ni == nj {
                mark_skip(st.plans[i], "overload", db.nodes[st.plans[i].fn_node].span);
            }
        }
    }
}

fn collect_fn_callees(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32) {
    st.plans[plan_idx].callee_start = st.callees.len as i32;
    st.plans[plan_idx].cond_start = st.cond_callees.len as i32;
    if !st.plans[plan_idx].skipped && st.plans[plan_idx].body_node >= 0 {
        walk_body_node(db, st, plan_idx, st.plans[plan_idx].body_node, false);
    }
    st.plans[plan_idx].callee_count = sub_i32(st.callees.len as i32, st.plans[plan_idx].callee_start);
    st.plans[plan_idx].cond_count = sub_i32(st.cond_callees.len as i32, st.plans[plan_idx].cond_start);
}

recursive fn dfs_cycle(db: const CompilerDb&, st: AnalysisState&, idx: i32) {
    let vs = st.plans[idx].visit_state;
    if vs == 2 || st.plans[idx].skipped { return; }
    st.plans[idx].visit_state = 1;
    let c_start = st.plans[idx].callee_start;
    let c_count = st.plans[idx].callee_count;
    for k in c_count {
        let target = st.callees[add_i32(c_start, k)];
        if target < 0 || target >= st.plans.len { continue; }
        if st.plans[target].visit_state == 1 {
            mark_skip(st.plans[idx], "recursion or call cycle", db.nodes[st.plans[idx].fn_node].span);
            mark_skip(st.plans[target], "recursion or call cycle", db.nodes[st.plans[target].fn_node].span);
        } else if st.plans[target].visit_state == 0 {
            dfs_cycle(db, st, target);
        }
    }
    st.plans[idx].visit_state = 2;
}

fn propagate_one_round(db: const CompilerDb&, st: AnalysisState&) -> bool {
    var changed = false;
    for i in st.plans.len {
        if st.plans[i].skipped { continue; }
        let cs = st.plans[i].callee_start;
        let cc = st.plans[i].callee_count;
        for k in cc {
            let t = st.callees[add_i32(cs, k)];
            if t < 0 || t >= st.plans.len { continue; }
            if st.plans[t].skipped {
                let tname = trim_ascii_ws(text_of(db, db.nodes[st.plans[t].fn_node].span));
                mark_skip_callee(st.plans[i], "calls skipped fn ", tname, db.nodes[st.plans[i].fn_node].span);
                changed = true;
                break;
            }
            if st.plans[t].may_abort && !st.plans[i].may_abort {
                st.plans[i].may_abort = true;
                changed = true;
            }
        }
        if st.plans[i].skipped { continue; }
        let qs = st.plans[i].cond_start;
        let qc = st.plans[i].cond_count;
        for k in qc {
            let t = st.cond_callees[add_i32(qs, k)];
            if t >= 0 && t < st.plans.len && st.plans[t].may_abort {
                mark_skip(
                    st.plans[i],
                    "aborting operand under short-circuit or conditional",
                    db.nodes[st.plans[i].fn_node].span,
                );
                changed = true;
                break;
            }
        }
    }
    return changed;
}

recursive fn dfs_topo(st: AnalysisState&, idx: i32) {
    if st.plans[idx].skipped || st.plans[idx].visit_state == 2 { return; }
    st.plans[idx].visit_state = 1;
    let cs = st.plans[idx].callee_start;
    let cc = st.plans[idx].callee_count;
    for k in cc {
        let t = st.callees[add_i32(cs, k)];
        if t >= 0 && t < st.plans.len && !st.plans[t].skipped && st.plans[t].visit_state == 0 {
            dfs_topo(st, t);
        }
    }
    st.plans[idx].visit_state = 2;
    st.plans[idx].topo_order = st.topo.len as i32;
    st.topo.push(idx);
}

fn analyze_functions(db: const CompilerDb&, st: AnalysisState&) {
    collect_target_fns(db, st);
    mark_overloads(db, st);
    for i in st.plans.len {
        if !st.plans[i].skipped {
            check_fn_header(db, st.plans[i]);
        }
    }
    for i in st.plans.len {
        collect_fn_callees(db, st, i as i32);
    }
    for i in st.plans.len {
        dfs_cycle(db, st, i as i32);
    }
    let max_rounds = add_i32(st.plans.len as i32, 2);
    for round in max_rounds {
        if !propagate_one_round(db, st) { break; }
    }
    for i in st.plans.len {
        st.plans[i].visit_state = 0;
    }
    for i in st.plans.len {
        dfs_topo(st, i as i32);
    }
}
