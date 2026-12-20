// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Function/type validation, --fn filtering with transitive closure,
// call-graph cycle detection, may-abort fixpoint, and topological ordering.

import std;
import model.db;
import config.loader;
import sema.types;

struct FnPlan {
    fn_node:       i32       = -1,
    fn_sym:        i32       = -1,
    file_id:       i32       = -1,
    body_node:     i32       = -1,
    ret_is_void:   bool      = false,
    ret_count:     i32       = 0,
    mut_ref_count: i32       = 0,
    may_abort:     bool      = false,
    selected:      bool      = true,
    skipped:       bool      = false,
    skip_reason:   u8[..160] = [],
    skip_line:     i32       = 0,
    skip_col:      i32       = 0,
    visit_state:   u8        = 0,
    topo_order:    i32       = -1,
    callee_start:  i32       = 0,
    callee_count:  i32       = 0,
    mangle_arity:  bool      = false,
}

const NODE_ABORT_UNKNOWN: u8 = 0;
const NODE_ABORT_PURE:    u8 = 1;
const NODE_ABORT_MAY:     u8 = 2;

struct AnalysisState {
    plans:          FnPlan[>..]&,
    callees:        i32[>..]&,
    topo:           i32[>..]&,
    used_types:     i32[>..]&,
    used_consts:    i32[>..]&,
    sym_to_plan:    i32[>..]&,
    node_abort:     u8[>..]&,
    debug_mode:     bool = false,
    bounded_loops:  bool = false,
    record_callees: bool = true,
}

fn is_scalar_ty_kind(k: TyKind) -> bool {
    return k == TyKind.Bool || is_int_ty(k);
}

recursive fn is_supported_slice_elem(db: const CompilerDb&, td: TypeDesc, depth: i32) -> bool {
    guard depth < 8 else { return false; }
    if is_scalar_ty_kind(td.elem_kind) || td.elem_kind == TyKind.ByteSlice { return true; }
    if td.elem_kind == TyKind.Enum {
        return td.sym_id >= 0 && enum_is_plain(db, td.sym_id);
    }
    if td.elem_kind == TyKind.Struct {
        return td.sym_id >= 0 && struct_is_supported(db, td.sym_id, add_i32(depth, 1));
    }
    return false;
}

recursive fn is_supported_value_ty(db: const CompilerDb&, td: TypeDesc, depth: i32) -> bool {
    guard depth < 8 else { return false; }
    if is_scalar_ty_kind(td.kind) { return true; }
    if td.kind == TyKind.ByteSlice { return !td.is_ref; }
    if td.kind == TyKind.Slice {
        return !td.is_ref && is_supported_slice_elem(db, td, depth);
    }
    if td.kind == TyKind.ByteBuf { return true; }
    if td.kind == TyKind.Enum {
        return td.sym_id >= 0 && enum_is_plain(db, td.sym_id);
    }
    if td.kind == TyKind.Struct {
        return td.sym_id >= 0 && struct_is_supported(db, td.sym_id, add_i32(depth, 1));
    }
    return false;
}

fn enum_is_plain(db: const CompilerDb&, sym_id: i32) -> bool {
    guard sym_id >= 0 && sym_id < db.symbols.len else { return false; }
    let node_id = db.symbols[sym_id].decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    var f = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if trim_ascii_ws(text_of(db, db.nodes[f].aux_span)).len > 0 {
            return false;
        }
        f = db.nodes[f].next;
    }
    return true;
}

recursive fn struct_is_supported(db: const CompilerDb&, sym_id: i32, depth: i32) -> bool {
    guard depth < 8 && sym_id >= 0 && sym_id < db.symbols.len else { return false; }
    let node_id = db.symbols[sym_id].decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    var f = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl {
            let ftd = parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
            if ftd.is_ref {
                return false;
            }
            if !is_supported_value_ty(db, ftd, depth) { return false; }
        }
        f = db.nodes[f].next;
    }
    return true;
}

fn is_supported_param_ty(db: const CompilerDb&, td: TypeDesc) -> bool {
    if td.kind == TyKind.ByteBuf { return td.is_ref && !td.is_const; }
    if td.kind == TyKind.ByteSlice { return !td.is_ref; }
    if td.kind == TyKind.Slice {
        if td.is_buf { return td.is_ref && !td.is_const && is_supported_slice_elem(db, td, 0); }
        return !td.is_ref && is_supported_slice_elem(db, td, 0);
    }
    if td.is_ref {
        if td.is_const {
            return td.kind == TyKind.Struct && td.sym_id >= 0 && struct_is_supported(db, td.sym_id, 0);
        }
        if is_scalar_ty_kind(td.kind) { return true; }
        return td.kind == TyKind.Struct && td.sym_id >= 0 && struct_is_supported(db, td.sym_id, 0);
    }
    return is_supported_value_ty(db, td, 0);
}

fn is_mut_ref_param(td: TypeDesc) -> bool {
    if td.kind == TyKind.ByteBuf || td.kind == TyKind.Struct {
        return td.is_ref && !td.is_const;
    }
    if td.kind == TyKind.ByteSlice {
        return !td.is_ref && !td.is_const;
    }
    if td.kind == TyKind.Slice {
        if td.is_buf { return td.is_ref && !td.is_const; }
        return !td.is_ref && !td.is_const;
    }
    return td.is_ref && !td.is_const && is_scalar_ty_kind(td.kind);
}

fn push_unique_i32(arr: i32[>..]&, val: i32) {
    guard val >= 0 else { return; }
    for x in arr {
        if x == val { return; }
    }
    arr.push(val);
}

recursive fn record_used_type(db: const CompilerDb&, st: AnalysisState&, td: TypeDesc, depth: i32) {
    guard depth < 8 else { return; }
    if td.kind == TyKind.Slice {
        if td.elem_kind == TyKind.Enum || td.elem_kind == TyKind.Struct {
            record_used_type(db, st, TypeDesc { kind: td.elem_kind, sym_id: td.sym_id, .. }, add_i32(depth, 1));
        }
        return;
    }
    if td.kind == TyKind.Enum {
        push_unique_i32(st.used_types, td.sym_id);
        return;
    }
    if td.kind == TyKind.Struct && td.sym_id >= 0 && td.sym_id < db.symbols.len {
        for x in st.used_types {
            if x == td.sym_id { return; }
        }
        let snode = db.symbols[td.sym_id].decl_node;
        if snode >= 0 && snode < db.nodes.len {
            var f = db.nodes[snode].first;
            for step in db.nodes.len {
                guard f >= 0 && f < db.nodes.len else { break; }
                if db.nodes[f].kind == AstKind.FieldDecl {
                    let ftd = parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
                    record_used_type(db, st, ftd, add_i32(depth, 1));
                }
                f = db.nodes[f].next;
            }
        }
        st.used_types.push(td.sym_id);
    }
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

fn check_return_types(db: const CompilerDb&, plan: FnPlan&, has_mut_byte_buf: bool) -> bool {
    let ret_sp = db.nodes[plan.fn_node].aux_span;
    let raw = trim_ascii_ws(text_of(db, ret_sp));
    if raw.len == 0 || raw == "void" {
        plan.ret_is_void = true;
        plan.ret_count = 0;
        return true;
    }
    var rest = raw;
    var count: i32 = 0;
    for step in 16 {
        let part, tail, has_comma = split_at_str(rest, ",");
        let td = parse_type_desc(db, part, ret_sp.file_id);
        if td.is_ref || td.kind == TyKind.ByteBuf {
            mark_skip(plan, "unsupported return type", ret_sp);
            return false;
        }
        if td.kind == TyKind.ByteSlice || td.kind == TyKind.Slice {
            if !td.is_const {
                mark_skip(plan, "unsupported return type", ret_sp);
                return false;
            }
            if has_mut_byte_buf {
                mark_skip(plan, "slice return with mutable buffer param", ret_sp);
                return false;
            }
        }
        if !is_supported_value_ty(db, td, 0) {
            mark_skip(plan, "unsupported return type", ret_sp);
            return false;
        }
        count = inc_i32(count);
        if !has_comma { break; }
        rest = tail;
    }
    plan.ret_is_void = false;
    plan.ret_count = count;
    return true;
}

fn check_fn_header(db: const CompilerDb&, plan: FnPlan&) -> bool {
    let flags = db.nodes[plan.fn_node].flags;
    let sp = db.nodes[plan.fn_node].span;
    if (flags & FN_FLAG_EXTERN) != 0 { mark_skip(plan, "extern fn", sp); return false; }
    if (flags & FN_FLAG_GENERIC) != 0 { mark_skip(plan, "generic fn", sp); return false; }
    if (flags & FN_FLAG_RECURSIVE) != 0 { mark_skip(plan, "recursive fn", sp); return false; }
    var mut_refs:         i32  = 0;
    var struct_mut_refs:  i32  = 0;
    var has_mut_byte_buf: bool = false;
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
            let td = parse_type_desc(db, ty_text, db.nodes[child].aux_span.file_id);
            if !is_supported_param_ty(db, td) {
                mark_skip(plan, "unsupported parameter type", db.nodes[child].span);
                return false;
            }
            if is_mut_ref_param(td) {
                mut_refs = inc_i32(mut_refs);
                if td.kind == TyKind.ByteBuf { has_mut_byte_buf = true; }
                if td.kind == TyKind.Struct {
                    struct_mut_refs = inc_i32(struct_mut_refs);
                    if struct_mut_refs > 1 {
                        mark_skip(plan, "multiple mutable struct& parameters", db.nodes[child].span);
                        return false;
                    }
                }
            }
        } else if ck == AstKind.Block {
            plan.body_node = child;
        }
        child = db.nodes[child].next;
    }
    plan.mut_ref_count = mut_refs;
    return check_return_types(db, plan, has_mut_byte_buf);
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

fn find_plan_by_node(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> i32 {
    guard node_id >= 0 && node_id < db.nodes.len else { return -1; }
    let sym = db.nodes[node_id].ref_sym;
    if sym >= 0 && sym < st.sym_to_plan.len {
        let pidx = st.sym_to_plan[sym];
        if pidx >= 0 {
            return pidx;
        }
    }
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let argc = count_call_args(db, node_id);
    for i in st.plans.len {
        let p_node = st.plans[i].fn_node;
        if trim_ascii_ws(text_of(db, db.nodes[p_node].span)) == name && count_fn_params(db, p_node) == argc {
            return i as i32;
        }
    }
    return find_plan_by_name(db, st, name);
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

fn is_debug_checked_bin(op: u8, ty: TyKind) -> bool {
    if !is_signed_ty(ty) { return false; }
    return op == TOK_PLUS || op == TOK_MINUS || op == TOK_MUL || op == TOK_DIV;
}

fn check_scalar_builtin_call(db: const CompilerDb&, node_id: i32) -> bool {
    guard db.nodes[node_id].kind == AstKind.CallExpr else { return false; }
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    if is_minmax_builtin(name) {
        let a0 = db.nodes[node_id].first;
        let a1 = if a0 >= 0 { db.nodes[a0].next } else { -1 };
        guard a0 >= 0 && a1 >= 0 && db.nodes[a1].next < 0 else { return false; }
        let t0 = db.nodes[a0].ty_kind;
        let t1 = db.nodes[a1].ty_kind;
        return is_int_or_lit(t0) && is_int_or_lit(t1) && unify_bin_int(t0, t1) != TyKind.Unknown;
    }
    if is_bit_builtin(name) {
        let a0 = db.nodes[node_id].first;
        guard a0 >= 0 && db.nodes[a0].next < 0 else { return false; }
        let t0 = db.nodes[a0].ty_kind;
        return t0 == TyKind.IntLit || (is_int_ty(t0) && !is_signed_ty(t0));
    }
    if is_mulhi_u64_builtin(name) {
        let a0 = db.nodes[node_id].first;
        let a1 = if a0 >= 0 { db.nodes[a0].next } else { -1 };
        guard a0 >= 0 && a1 >= 0 && db.nodes[a1].next < 0 else { return false; }
        return is_int_or_lit(db.nodes[a0].ty_kind) && is_int_or_lit(db.nodes[a1].ty_kind);
    }
    if is_read_u64le_builtin(name) {
        let a0 = db.nodes[node_id].first;
        let a1 = if a0 >= 0 { db.nodes[a0].next } else { -1 };
        guard a0 >= 0 && a1 >= 0 && db.nodes[a1].next < 0 else { return false; }
        let bt = db.nodes[a0].ty_kind;
        return (bt == TyKind.ByteSlice || bt == TyKind.ByteBuf) && is_int_or_lit(db.nodes[a1].ty_kind);
    }
    if is_ct_barrier_builtin(name) {
        let a0 = db.nodes[node_id].first;
        guard a0 >= 0 && db.nodes[a0].next < 0 else { return false; }
        let base = strip_ns_prefix(name);
        let t0 = db.nodes[a0].ty_kind;
        let want = if base == "ct_barrier_u8" {
            TyKind.U8
        } else if base == "ct_barrier_u32" {
            TyKind.U32
        } else {
            TyKind.U64
        };
        return t0 == TyKind.IntLit || t0 == want;
    }
    return false;
}

fn is_alias_sensitive_param(td: TypeDesc) -> bool {
    return is_mut_ref_param(td) || td.kind == TyKind.Struct || is_slice_or_buf_ty(td.kind);
}

recursive fn subtree_mentions_ident(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if db.nodes[node_id].kind == AstKind.Ident {
        return trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == name;
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_mentions_ident(db, child, name) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

fn check_one_mut_ref_alias(
    db:     const CompilerDb&,
    plan:   FnPlan&,
    fn_n:   i32,
    call_n: i32,
    i_idx:  i32,
    name:   const u8[:],
) -> bool {
    var p2 = db.nodes[fn_n].first;
    var a2 = db.nodes[call_n].first;
    for j in db.nodes.len {
        guard p2 >= 0 && a2 >= 0 && db.nodes[p2].kind == AstKind.ParamDecl else { break; }
        if j != i_idx {
            let p2td = parse_type_desc(db, text_of(db, db.nodes[p2].aux_span), db.nodes[p2].aux_span.file_id);
            if is_alias_sensitive_param(p2td) && subtree_mentions_ident(db, a2, name) {
                mark_skip(plan, "aliased mutable ref argument", db.nodes[a2].span);
                return false;
            }
        }
        p2 = db.nodes[p2].next;
        a2 = db.nodes[a2].next;
    }
    return true;
}

fn check_call_mut_ref_aliasing(
    db:         const CompilerDb&,
    st:         const AnalysisState&,
    plan:       FnPlan&,
    node_id:    i32,
    callee_idx: i32,
) -> bool {
    let fn_n = st.plans[callee_idx].fn_node;
    var pnode = db.nodes[fn_n].first;
    var anode = db.nodes[node_id].first;
    for i in db.nodes.len {
        guard pnode >= 0 && anode >= 0 && db.nodes[pnode].kind == AstKind.ParamDecl else { break; }
        let ptd = parse_type_desc(db, text_of(db, db.nodes[pnode].aux_span), db.nodes[pnode].aux_span.file_id);
        if is_mut_ref_param(ptd) {
            if db.nodes[anode].kind != AstKind.Ident {
                mark_skip(plan, "non-identifier mutable ref argument", db.nodes[anode].span);
                return false;
            }
            if (db.nodes[anode].flags & IDENT_FLAG_IMMUT) != 0 {
                mark_skip(plan, "immutable mutable ref argument", db.nodes[anode].span);
                return false;
            }
            let aname = trim_ascii_ws(text_of(db, db.nodes[anode].span));
            if !check_one_mut_ref_alias(db, plan, fn_n, node_id, i as i32, aname) {
                return false;
            }
        }
        pnode = db.nodes[pnode].next;
        anode = db.nodes[anode].next;
    }
    return true;
}

fn check_call_node(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, node_id: i32) {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let sp = db.nodes[node_id].span;
    if name == "assert" && db.nodes[node_id].kind == AstKind.CallExpr {
        st.plans[plan_idx].may_abort = true;
        return;
    }
    if db.nodes[node_id].kind == AstKind.UfcsCallExpr
        && (name == "push" || name == "append" || name == "pop" || name == "clear" || name == "resize") {
        let recv = db.nodes[node_id].first;
        let is_buf_recv = recv >= 0
            && (db.nodes[recv].ty_kind == TyKind.ByteBuf || (db.nodes[recv].flags & IDENT_FLAG_BUF) != 0);
        if is_buf_recv {
            if name == "pop" || name == "clear" {
                let p = db.nodes[node_id].parent;
                let ok_stmt = p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.Block && db.nodes[recv].next < 0;
                if ok_stmt {
                    if name == "pop" { st.plans[plan_idx].may_abort = true; }
                    return;
                }
            } else if name == "resize" {
                let p = db.nodes[node_id].parent;
                let arg0 = db.nodes[recv].next;
                let ok_stmt = p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.Block
                    && arg0 >= 0 && db.nodes[arg0].next < 0;
                if ok_stmt {
                    st.plans[plan_idx].may_abort = true;
                    return;
                }
            } else {
                return;
            }
        }
    }
    let callee_idx = find_plan_by_node(db, st, node_id);
    let is_ext_builtin = callee_idx >= 0 && callee_idx < st.plans.len
        && (db.nodes[st.plans[callee_idx].fn_node].flags & FN_FLAG_EXTERN) != 0
        && check_scalar_builtin_call(db, node_id);
    if is_ext_builtin {
        return;
    }
    if callee_idx < 0 {
        if check_scalar_builtin_call(db, node_id) {
            return;
        }
        mark_skip_callee(st.plans[plan_idx], "call to unknown or stdlib fn ", name, sp);
        return;
    }
    if st.plans[callee_idx].mut_ref_count > 0 {
        if !check_call_mut_ref_aliasing(db, st, st.plans[plan_idx], node_id, callee_idx) {
            return;
        }
    }
    if st.record_callees {
        st.callees.push(callee_idx);
    }
}

recursive fn block_has_defer_hazard(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.DeferStmt || k == AstKind.ReturnStmt || k == AstKind.BreakStmt
        || k == AstKind.ContinueStmt || k == AstKind.ForStmt || k == AstKind.WhileStmt
        || k == AstKind.LoopStmt || k == AstKind.UnresolvedHazard {
        return true;
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if block_has_defer_hazard(db, child) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

fn is_supported_defer(db: const CompilerDb&, node_id: i32) -> bool {
    let p = db.nodes[node_id].parent;
    guard p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.Block else { return false; }
    let gp = db.nodes[p].parent;
    guard gp >= 0 && gp < db.nodes.len && db.nodes[gp].kind == AstKind.FnDecl else { return false; }
    let inner = db.nodes[node_id].first;
    guard inner >= 0 && inner < db.nodes.len && db.nodes[inner].kind == AstKind.Block else { return false; }
    return !block_has_defer_hazard(db, inner);
}

fn check_unsupported_kind(db: const CompilerDb&, plan: FnPlan&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    let sp = db.nodes[node_id].span;
    if k == AstKind.SliceExpr {
        let flags = db.nodes[node_id].flags;
        let base = db.nodes[node_id].first;
        let ok_base = base >= 0 && is_slice_or_buf_ty(db.nodes[base].ty_kind);
        if (flags & SLICE_FLAG_COLON) != 0 || !ok_base {
            mark_skip(plan, "slice expression", sp);
            return true;
        }
        return false;
    }
    if k == AstKind.DeferStmt {
        if !is_supported_defer(db, node_id) {
            mark_skip(plan, "defer statement", sp);
            return true;
        }
        return false;
    }
    if k == AstKind.UnresolvedHazard { mark_skip(plan, "unrecognized syntax", sp); return true; }
    if k == AstKind.ForStmt {
        let flags = db.nodes[node_id].flags;
        if (flags & FOR_FLAG_CONST) != 0 {
            mark_skip(plan, "const for loop", sp);
            return true;
        }
        let vraw = trim_ascii_ws(text_of(db, sp));
        if slice_find(vraw, ",") >= 0 && (flags & FOR_FLAG_ELEM_IDX) == 0 {
            mark_skip(plan, "multi-binder for loop", sp);
            return true;
        }
        if (flags & FOR_FLAG_RANGE) == 0 && (flags & FOR_FLAG_ELEM) == 0 {
            mark_skip(plan, "unsupported for loop target", sp);
            return true;
        }
    }
    return false;
}

fn check_assign_stmt(db: const CompilerDb&, st: AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let op = db.nodes[node_id].op_tok;
    let sp = db.nodes[node_id].span;
    if op == TOK_REBIND { mark_skip(plan, "reference rebind .=", sp); return false; }
    let lhs = trim_ascii_ws(text_of(db, sp));
    if (db.nodes[node_id].flags & ASSIGN_FLAG_IMMUT) != 0 {
        mark_skip(plan, "assignment to immutable or loop binding", sp);
        return false;
    }
    if (db.nodes[node_id].flags & ASSIGN_FLAG_INDEX) != 0 {
        if op != TOK_ASSIGN || db.nodes[node_id].ty_kind == TyKind.Unsupported || db.nodes[node_id].ty_kind == TyKind.Unknown {
            mark_skip(plan, "field or index assignment", sp);
            return false;
        }
        plan.may_abort = true;
        return true;
    }
    if slice_find(lhs, "[") >= 0 {
        mark_skip(plan, "field or index assignment", sp);
        return false;
    }
    if slice_find(lhs, ".") >= 0 {
        if (db.nodes[node_id].flags & ASSIGN_FLAG_FIELD) == 0 || slice_find(lhs, ",") >= 0 {
            mark_skip(plan, "field or index assignment", sp);
            return false;
        }
        let ssym = db.nodes[node_id].ty_sym;
        if ssym < 0 || !struct_is_supported(db, ssym, 0) {
            mark_skip(plan, "field or index assignment", sp);
            return false;
        }
    }
    if op == TOK_DIVEQ || op == TOK_MODEQ { plan.may_abort = true; }
    if st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
        if op == TOK_PLUSEQ || op == TOK_MINUSEQ || op == TOK_MULEQ || op == TOK_INC || op == TOK_DEC {
            plan.may_abort = true;
        }
    }
    return true;
}

fn is_const_array_sym(db: const CompilerDb&, sym: i32) -> bool {
    guard sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym else { return false; }
    let decl_n = db.symbols[sym].decl_node;
    guard decl_n >= 0 && decl_n < db.nodes.len && db.nodes[decl_n].kind == AstKind.ConstDecl else { return false; }
    let rhs = db.nodes[decl_n].first;
    guard rhs >= 0 && rhs < db.nodes.len && db.nodes[rhs].kind == AstKind.ArrayLit else { return false; }
    let td = parse_type_desc(db, text_of(db, db.symbols[sym].type_span));
    if td.elem_kind == TyKind.Struct && !struct_is_supported(db, td.sym_id, 0) {
        return false;
    }
    let _, is_fixed = split_fixed_array_ty(trim_ascii_ws(text_of(db, db.symbols[sym].type_span)));
    return is_fixed;
}

fn record_ident_const(db: const CompilerDb&, st: AnalysisState&, file_id: i32, txt: const u8[:]) {
    let p = trim_ascii_ws(txt);
    guard p.len > 0 && p != "_" && p[0] != '\'' && p[0] != '"' && p[0] != '-' else { return; }
    let sym = find_symbol_in_file(db, file_id, p);
    if sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym {
        let td = parse_type_desc(db, text_of(db, db.symbols[sym].type_span), db.symbols[sym].type_span.file_id);
        if is_scalar_ty_kind(td.kind) || td.kind == TyKind.Void {
            push_unique_i32(st.used_consts, sym);
        } else if is_const_array_sym(db, sym) {
            if td.sym_id >= 0 && (td.elem_kind == TyKind.Enum || td.elem_kind == TyKind.Struct) {
                record_used_type(db, st, TypeDesc { kind: td.elem_kind, sym_id: td.sym_id, .. }, 0);
            }
            push_unique_i32(st.used_consts, sym);
        }
    }
}

fn record_match_arm_consts(db: const CompilerDb&, st: AnalysisState&, sp: Span) {
    let raw = trim_ascii_ws(text_of(db, sp));
    var rest = raw;
    for step in inc_i64(raw.len) {
        let part, tail, has_comma = split_match_pat(rest);
        record_ident_const(db, st, sp.file_id, part);
        if !has_comma { break; }
        rest = tail;
    }
}

recursive fn collect_expr_consts(db: const CompilerDb&, st: AnalysisState&, node_id: i32) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.Ident {
        record_ident_const(db, st, db.nodes[node_id].span.file_id, text_of(db, db.nodes[node_id].span));
    } else if k == AstKind.FieldExpr && db.nodes[node_id].ty_kind == TyKind.Enum {
        record_used_type(db, st, TypeDesc { kind: TyKind.Enum, sym_id: db.nodes[node_id].ty_sym, .. }, 0);
    } else if k == AstKind.MatchArm {
        record_match_arm_consts(db, st, db.nodes[node_id].span);
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        collect_expr_consts(db, st, child);
        child = db.nodes[child].next;
    }
}

fn find_used_const_idx(st: const AnalysisState&, sym_id: i32) -> i32 {
    for i in st.used_consts.len {
        if st.used_consts[i] == sym_id { return i as i32; }
    }
    return -1;
}

recursive fn collect_const_rhs_deps(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    vis:     u8[>..]&,
    sorted:  i32[>..]&,
) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    if db.nodes[node_id].kind == AstKind.Ident {
        let sym = find_symbol_in_file(db, db.nodes[node_id].span.file_id, trim_ascii_ws(text_of(db, db.nodes[node_id].span)));
        let idx = find_used_const_idx(st, sym);
        if idx >= 0 && vis[idx] == 0 {
            dfs_const_topo(db, st, idx, vis, sorted);
        }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        collect_const_rhs_deps(db, st, child, vis, sorted);
        child = db.nodes[child].next;
    }
}

recursive fn dfs_const_topo(
    db:     const CompilerDb&,
    st:     const AnalysisState&,
    idx:    i32,
    vis:    u8[>..]&,
    sorted: i32[>..]&,
) {
    guard idx >= 0 && idx < st.used_consts.len && vis[idx] == 0 else { return; }
    vis[idx] = 1;
    let sym_id = st.used_consts[idx];
    let decl_n = db.symbols[sym_id].decl_node;
    if decl_n >= 0 && decl_n < db.nodes.len {
        collect_const_rhs_deps(db, st, db.nodes[decl_n].first, vis, sorted);
    }
    vis[idx] = 2;
    sorted.push(sym_id);
}

fn close_and_sort_consts(db: const CompilerDb&, st: AnalysisState&) {
    for ti in st.used_types.len {
        let sym_id = st.used_types[ti];
        if db.symbols[sym_id].kind != SymKind.StructSym { continue; }
        let snode = db.symbols[sym_id].decl_node;
        guard snode >= 0 && snode < db.nodes.len else { continue; }
        var f = db.nodes[snode].first;
        for step in db.nodes.len {
            guard f >= 0 && f < db.nodes.len else { break; }
            if db.nodes[f].kind == AstKind.FieldDecl && db.nodes[f].first >= 0 {
                collect_expr_consts(db, st, db.nodes[f].first);
            }
            f = db.nodes[f].next;
        }
    }
    let max_rounds = inc_i32(db.symbols.len as i32);
    for round in max_rounds {
        let before = st.used_consts.len;
        for ci in before {
            let sym_id = st.used_consts[ci];
            let decl_n = db.symbols[sym_id].decl_node;
            if decl_n >= 0 && decl_n < db.nodes.len {
                collect_expr_consts(db, st, db.nodes[decl_n].first);
            }
        }
        if st.used_consts.len == before { break; }
    }
    var vis:    u8[>..]  = [];
    var sorted: i32[>..] = [];
    for i in st.used_consts.len { vis.push(0); }
    for i in st.used_consts.len {
        if vis[i] == 0 {
            dfs_const_topo(db, st, i as i32, vis, sorted);
        }
    }
    st.used_consts.clear();
    for i in sorted.len { st.used_consts.push(sorted[i]); }
}

fn check_node_constraints(db: const CompilerDb&, st: AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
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
        let ann = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
        if ann.len > 0 {
            let td = parse_type_desc(db, ann, db.nodes[node_id].aux_span.file_id);
            if !is_supported_value_ty(db, td, 0) {
                mark_skip(plan, "unsupported local type", sp);
                return false;
            }
        }
        if db.nodes[node_id].ty_kind == TyKind.Unsupported {
            mark_skip(plan, "unsupported local type", sp);
            return false;
        }
    }
    if k == AstKind.AssignStmt { return check_assign_stmt(db, st, plan, node_id); }
    if k == AstKind.IndexExpr || k == AstKind.SliceExpr {
        let base = db.nodes[node_id].first;
        if base < 0 || !is_slice_or_buf_ty(db.nodes[base].ty_kind) {
            mark_skip(plan, if k == AstKind.SliceExpr { "slice expression" } else { "non-byte indexing" }, sp);
            return false;
        }
        plan.may_abort = true;
    }
    if k == AstKind.CastExpr {
        let td = parse_type_desc(db, text_of(db, db.nodes[node_id].aux_span), db.nodes[node_id].aux_span.file_id);
        if !is_scalar_ty_kind(td.kind) {
            mark_skip(plan, "unsupported cast target", sp);
            return false;
        }
        if st.debug_mode && db.nodes[node_id].cast_mode == CastMode.CheckedAs {
            plan.may_abort = true;
        }
    }
    if k == AstKind.BinaryExpr {
        let op = db.nodes[node_id].op_tok;
        if !is_supported_bin_op(op) { mark_skip(plan, "unsupported binary operator", sp); return false; }
        if op == TOK_DIV || op == TOK_MOD { plan.may_abort = true; }
        if st.debug_mode && is_debug_checked_bin(op, db.nodes[node_id].ty_kind) {
            plan.may_abort = true;
        }
    }
    if k == AstKind.UnaryExpr && db.nodes[node_id].op_tok == TOK_MINUS {
        if st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) { plan.may_abort = true; }
    }
    if k == AstKind.MatchArm {
        record_match_arm_consts(db, st, sp);
    }
    if k == AstKind.Ident {
        let txt = trim_ascii_ws(text_of(db, sp));
        if txt.len > 0 && txt[0] == '"' {
            let p = db.nodes[node_id].parent;
            let ok_cmp = p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.BinaryExpr
                && (db.nodes[p].op_tok == TOK_EQ || db.nodes[p].op_tok == TOK_NE);
            if !ok_cmp {
                mark_skip(plan, "string literal", sp);
                return false;
            }
            return true;
        }
        let sym = find_symbol_in_file(db, sp.file_id, txt);
        if sym < 0 && slice_find(txt, "::") >= 0 {
            let dot = slice_find(txt, ".");
            if dot < 0 {
                mark_skip(plan, "unresolved qualified symbol", sp);
                return false;
            }
        }
        if sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym {
            let decl_n = db.symbols[sym].decl_node;
            if decl_n >= 0 && decl_n < db.nodes.len && db.nodes[decl_n].kind == AstKind.LetDecl && db.nodes[decl_n].op_tok == TOK_VAR {
                mark_skip(plan, "global mutable variable", sp);
                return false;
            }
            let td = parse_type_desc(db, text_of(db, db.symbols[sym].type_span), db.symbols[sym].type_span.file_id);
            if !is_scalar_ty_kind(td.kind) && td.kind != TyKind.Void && !is_const_array_sym(db, sym) {
                mark_skip(plan, "non-scalar const", sp);
                return false;
            }
        }
        record_ident_const(db, st, sp.file_id, txt);
    }
    if k == AstKind.StructLit {
        let sym = find_symbol_in_file(db, sp.file_id, trim_ascii_ws(text_of(db, sp)));
        if sym < 0 || !struct_is_supported(db, sym, 0) {
            mark_skip(plan, "unsupported struct literal", sp);
            return false;
        }
        record_used_type(db, st, TypeDesc { kind: TyKind.Struct, sym_id: sym, .. }, 0);
    }
    return true;
}

recursive fn walk_body_node(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, node_id: i32) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    guard !st.plans[plan_idx].skipped else { return; }
    if check_unsupported_kind(db, st.plans[plan_idx], node_id) { return; }
    if !check_node_constraints(db, st, st.plans[plan_idx], node_id) { return; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        check_call_node(db, st, plan_idx, node_id);
    }
    if k == AstKind.FieldExpr && db.nodes[node_id].ty_kind == TyKind.Enum {
        record_used_type(db, st, TypeDesc { kind: TyKind.Enum, sym_id: db.nodes[node_id].ty_sym, .. }, 0);
    }
    if k == AstKind.FieldExpr && trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span)) == "cap" {
        let base = db.nodes[node_id].first;
        if base >= 0 && is_slice_or_buf_ty(db.nodes[base].ty_kind) {
            mark_skip(st.plans[plan_idx], "slice or buffer .cap", db.nodes[node_id].span);
            return;
        }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        let next_c = db.nodes[child].next;
        walk_body_node(db, st, plan_idx, child);
        child = next_c;
    }
}

fn collect_header_types(db: const CompilerDb&, st: AnalysisState&, fn_node: i32) {
    var child = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            let td = parse_type_desc(db, text_of(db, db.nodes[child].aux_span));
            record_used_type(db, st, td, 0);
        }
        child = db.nodes[child].next;
    }
    let raw = trim_ascii_ws(text_of(db, db.nodes[fn_node].aux_span));
    if raw.len == 0 || raw == "void" { return; }
    var rest = raw;
    for step in 16 {
        let part, tail, has_comma = split_at_str(rest, ",");
        record_used_type(db, st, parse_type_desc(db, part), 0);
        if !has_comma { break; }
        rest = tail;
    }
}

fn collect_target_fns(db: const CompilerDb&, st: AnalysisState&) {
    st.sym_to_plan.clear();
    for s in db.symbols.len {
        st.sym_to_plan.push(-1);
    }
    for fi in db.files.len {
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            if db.nodes[cur].kind == AstKind.FnDecl {
                let fn_sym = db.nodes[cur].ref_sym;
                let plan_idx = st.plans.len as i32;
                st.plans.push(FnPlan {
                    fn_node:  cur,
                    fn_sym:   fn_sym,
                    file_id:  fi as i32,
                    selected: db.files[fi].is_target,
                    ..
                });
                if fn_sym >= 0 && fn_sym < st.sym_to_plan.len && st.sym_to_plan[fn_sym] < 0 {
                    st.sym_to_plan[fn_sym] = plan_idx;
                }
            }
            cur = db.nodes[cur].next;
        }
    }
}

fn fn_matches_filter(name: const u8[:], filter_csv: const u8[:]) -> bool {
    let f = trim_ascii_ws(filter_csv);
    if f.len == 0 || f == "*" { return true; }
    var rest = f;
    for step in inc_i64(f.len) {
        let pat, tail, has_comma = split_at_str(rest, ",");
        let p = trim_ascii_ws(pat);
        if p.len > 0 && glob_match(p, name) { return true; }
        if !has_comma { break; }
        rest = tail;
    }
    return false;
}

fn mark_overloads(db: const CompilerDb&, st: AnalysisState&) {
    for i in st.plans.len {
        if !st.plans[i].selected { continue; }
        let ni = trim_ascii_ws(text_of(db, db.nodes[st.plans[i].fn_node].span));
        let ai = count_fn_params(db, st.plans[i].fn_node);
        for j in st.plans.len {
            if i == j || !st.plans[j].selected { continue; }
            let nj = trim_ascii_ws(text_of(db, db.nodes[st.plans[j].fn_node].span));
            if ni == nj {
                if ai == count_fn_params(db, st.plans[j].fn_node) {
                    mark_skip(st.plans[i], "overload", db.nodes[st.plans[i].fn_node].span);
                } else {
                    st.plans[i].mangle_arity = true;
                }
            }
        }
    }
}

fn collect_fn_callees(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32) {
    st.plans[plan_idx].callee_start = st.callees.len as i32;
    if !st.plans[plan_idx].skipped && st.plans[plan_idx].body_node >= 0 {
        walk_body_node(db, st, plan_idx, st.plans[plan_idx].body_node);
    }
    st.plans[plan_idx].callee_count = sub_i32(st.callees.len as i32, st.plans[plan_idx].callee_start);
}

recursive fn dfs_cycle(db: const CompilerDb&, st: AnalysisState&, idx: i32) {
    let vs = st.plans[idx].visit_state;
    if vs == 2 || !st.plans[idx].selected || st.plans[idx].skipped { return; }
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
        if !st.plans[i].selected || st.plans[i].skipped { continue; }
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
    }
    return changed;
}

recursive fn dfs_topo(st: AnalysisState&, idx: i32) {
    if !st.plans[idx].selected || st.plans[idx].skipped || st.plans[idx].visit_state == 2 { return; }
    st.plans[idx].visit_state = 1;
    let cs = st.plans[idx].callee_start;
    let cc = st.plans[idx].callee_count;
    for k in cc {
        let t = st.callees[add_i32(cs, k)];
        if t >= 0 && t < st.plans.len && st.plans[t].selected && !st.plans[t].skipped && st.plans[t].visit_state == 0 {
            dfs_topo(st, t);
        }
    }
    st.plans[idx].visit_state = 2;
    st.plans[idx].topo_order = st.topo.len as i32;
    st.topo.push(idx);
}

recursive fn compute_node_abort(db: const CompilerDb&, st: AnalysisState&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if node_id < st.node_abort.len {
        let cached = st.node_abort[node_id];
        if cached != NODE_ABORT_UNKNOWN {
            return cached == NODE_ABORT_MAY;
        }
    }
    var aborts = false;
    let k = db.nodes[node_id].kind;
    if k == AstKind.IndexExpr || k == AstKind.SliceExpr {
        aborts = true;
    } else if k == AstKind.AssignStmt && (db.nodes[node_id].flags & ASSIGN_FLAG_INDEX) != 0 {
        aborts = true;
    } else if k == AstKind.BinaryExpr {
        let op = db.nodes[node_id].op_tok;
        if op == TOK_DIV || op == TOK_MOD { aborts = true; }
        else if st.debug_mode && is_debug_checked_bin(op, db.nodes[node_id].ty_kind) { aborts = true; }
    } else if k == AstKind.UnaryExpr && db.nodes[node_id].op_tok == TOK_MINUS {
        if st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) { aborts = true; }
    } else if k == AstKind.CastExpr && st.debug_mode && db.nodes[node_id].cast_mode == CastMode.CheckedAs {
        aborts = true;
    } else if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
        if name == "assert" && k == AstKind.CallExpr {
            aborts = true;
        } else if (name == "pop" || name == "resize") && k == AstKind.UfcsCallExpr {
            let recv = db.nodes[node_id].first;
            if recv >= 0 && (db.nodes[recv].ty_kind == TyKind.ByteBuf || (db.nodes[recv].flags & IDENT_FLAG_BUF) != 0) {
                aborts = true;
            }
        } else {
            let idx = find_plan_by_node(db, st, node_id);
            if idx >= 0 && idx < st.plans.len && st.plans[idx].may_abort { aborts = true; }
        }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if compute_node_abort(db, st, child) { aborts = true; }
        child = db.nodes[child].next;
    }
    if node_id < st.node_abort.len {
        st.node_abort[node_id] = if aborts { NODE_ABORT_MAY } else { NODE_ABORT_PURE };
    }
    return aborts;
}

fn fill_node_abort_cache(db: const CompilerDb&, st: AnalysisState&) {
    st.node_abort.clear();
    for i in db.nodes.len {
        st.node_abort.push(NODE_ABORT_UNKNOWN);
    }
    for i in st.plans.len {
        if st.plans[i].selected && !st.plans[i].skipped && st.plans[i].body_node >= 0 {
            compute_node_abort(db, st, st.plans[i].body_node);
        }
    }
}

fn node_may_abort(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if node_id < st.node_abort.len {
        let cached = st.node_abort[node_id];
        if cached != NODE_ABORT_UNKNOWN {
            return cached == NODE_ABORT_MAY;
        }
    }
    return false;
}

fn analyze_functions(db: const CompilerDb&, st: AnalysisState&, filter_csv: const u8[:]) {
    collect_target_fns(db, st);
    let has_filter = trim_ascii_ws(filter_csv).len > 0 && trim_ascii_ws(filter_csv) != "*";
    for i in st.plans.len {
        let is_targ = db.files[st.plans[i].file_id].is_target;
        let name = trim_ascii_ws(text_of(db, db.nodes[st.plans[i].fn_node].span));
        st.plans[i].selected = is_targ && (!has_filter || fn_matches_filter(name, filter_csv));
    }
    for i in st.plans.len {
        if st.plans[i].selected {
            check_fn_header(db, st.plans[i]);
        }
    }
    let max_rounds = add_i32(st.plans.len as i32, 2);
    for round in max_rounds {
        st.callees.clear();
        for i in st.plans.len {
            if st.plans[i].selected {
                collect_fn_callees(db, st, i as i32);
            } else {
                st.plans[i].callee_start = 0;
                st.plans[i].callee_count = 0;
            }
        }
        if !has_filter && db.files.len <= 1 { break; }
        var added = false;
        for i in st.plans.len {
            if !st.plans[i].selected || st.plans[i].skipped { continue; }
            let cs = st.plans[i].callee_start;
            let cc = st.plans[i].callee_count;
            for k in cc {
                let t = st.callees[add_i32(cs, k)];
                if t >= 0 && t < st.plans.len && !st.plans[t].selected {
                    st.plans[t].selected = true;
                    check_fn_header(db, st.plans[t]);
                    added = true;
                }
            }
        }
        if !added { break; }
    }
    mark_overloads(db, st);
    for i in st.plans.len {
        dfs_cycle(db, st, i as i32);
    }
    for round in max_rounds {
        if !propagate_one_round(db, st) { break; }
    }
    st.used_types.clear();
    st.used_consts.clear();
    st.record_callees = false;
    for i in st.plans.len {
        if st.plans[i].selected && !st.plans[i].skipped {
            collect_header_types(db, st, st.plans[i].fn_node);
            if st.plans[i].body_node >= 0 {
                walk_body_node(db, st, i as i32, st.plans[i].body_node);
            }
        }
    }
    st.record_callees = true;
    close_and_sort_consts(db, st);
    fill_node_abort_cache(db, st);
    for i in st.plans.len { st.plans[i].visit_state = 0; }
    for i in st.plans.len { dfs_topo(st, i as i32); }
}
