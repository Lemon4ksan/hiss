// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Goose expression/statement type inference, §6.1 operand unification,
// and §6.3 implicit integer widening coercion annotation.

import std;
import model.db;

struct TypeDesc {
    kind:      TyKind = TyKind.Unknown,
    sym_id:    i32    = -1,
    elem_kind: TyKind = TyKind.Unknown,
    is_ref:    bool   = false,
    is_const:  bool   = false,
    is_buf:    bool   = false,
}

struct ScopeEntry {
    name:           Span,
    ty:             TypeDesc,
    depth:          i32  = 0,
    is_var:         bool = false,
    is_slice_alias: bool = false,
}

struct TypeCtx {
    locals:    ScopeEntry[>..]&,
    ret_kinds: TyKind[>..]&,
    ret_syms:  i32[>..]&,
    ret_elems: TyKind[>..]&,
    cur_depth: i32 = 0,
}

fn unknown_ty() -> TypeDesc {
    return TypeDesc { .. };
}

fn prim_ty(k: TyKind) -> TypeDesc {
    return TypeDesc { kind: k, .. };
}

fn parse_slice_elem_ty(db: const CompilerDb&, raw: const u8[:], file_id: i32 = -1) -> TypeDesc {
    let e = trim_ascii_ws(raw);
    if e.len == 0 || slice_starts_with(e, "const ") {
        return TypeDesc { kind: TyKind.Unsupported, .. };
    }
    if slice_find(e, "[") >= 0 || slice_find(e, "]") >= 0 || slice_find(e, "&") >= 0 {
        return TypeDesc { kind: TyKind.Unsupported, .. };
    }
    if slice_find(e, "?") >= 0 || slice_find(e, "<") >= 0 {
        return TypeDesc { kind: TyKind.Unsupported, .. };
    }
    let pk = ty_kind_from_prim_name(e);
    if pk != TyKind.Unknown && pk != TyKind.Void {
        return prim_ty(pk);
    }
    let sym = find_symbol_in_file(db, file_id, e);
    if sym >= 0 && sym < db.symbols.len {
        let sk = db.symbols[sym].kind;
        if sk == SymKind.StructSym {
            return TypeDesc { kind: TyKind.Struct, sym_id: sym, .. };
        }
        if sk == SymKind.EnumSym {
            return TypeDesc { kind: TyKind.Enum, sym_id: sym, .. };
        }
    }
    return TypeDesc { kind: TyKind.Unsupported, .. };
}

fn parse_slice_or_buf_ty(
    db:       const CompilerDb&,
    t:        const u8[:],
    is_const: bool,
    is_ref:   bool,
    file_id:  i32 = -1,
) -> TypeDesc {
    if t == "u8[:]" {
        return TypeDesc { kind: TyKind.ByteSlice, elem_kind: TyKind.U8, is_ref: is_ref, is_const: is_const, .. };
    }
    if t == "u8[>..]" || is_bounded_byte_vec_ty(t) {
        return TypeDesc { kind: TyKind.ByteBuf, elem_kind: TyKind.U8, is_ref: is_ref, is_const: is_const, is_buf: true, .. };
    }
    if slice_ends_with(t, "[>..]") && t.len > 5 {
        let elem_raw = trim_ascii_ws(t[..sub_i64(t.len, 5)]);
        if elem_raw == "u8" {
            return TypeDesc { kind: TyKind.ByteBuf, elem_kind: TyKind.U8, is_ref: is_ref, is_const: is_const, is_buf: true, .. };
        }
        let etd = parse_slice_elem_ty(db, elem_raw, file_id);
        if etd.kind == TyKind.Unsupported || etd.kind == TyKind.Unknown {
            return TypeDesc { kind: TyKind.Unsupported, .. };
        }
        return TypeDesc { kind: TyKind.Slice, sym_id: etd.sym_id, elem_kind: etd.kind, is_ref: is_ref, is_const: is_const, is_buf: true };
    }
    if slice_ends_with(t, "[:]") && t.len > 3 {
        let elem_raw = trim_ascii_ws(t[..sub_i64(t.len, 3)]);
        if elem_raw == "u8" {
            return TypeDesc { kind: TyKind.ByteSlice, elem_kind: TyKind.U8, is_ref: is_ref, is_const: is_const, .. };
        }
        let etd = parse_slice_elem_ty(db, elem_raw, file_id);
        if etd.kind == TyKind.Unsupported || etd.kind == TyKind.Unknown {
            return TypeDesc { kind: TyKind.Unsupported, .. };
        }
        return TypeDesc { kind: TyKind.Slice, sym_id: etd.sym_id, elem_kind: etd.kind, is_ref: is_ref, is_const: is_const, .. };
    }
    let elem_raw, is_fixed = split_fixed_array_ty(t);
    if is_fixed {
        if elem_raw == "u8" {
            return TypeDesc { kind: TyKind.ByteSlice, elem_kind: TyKind.U8, is_ref: is_ref, is_const: is_const, .. };
        }
        if elem_raw == "const u8[:]" || elem_raw == "u8[:]" {
            return TypeDesc { kind: TyKind.Slice, elem_kind: TyKind.ByteSlice, is_ref: is_ref, is_const: true, .. };
        }
        let etd = parse_slice_elem_ty(db, elem_raw, file_id);
        if etd.kind == TyKind.Unsupported || etd.kind == TyKind.Unknown {
            return TypeDesc { kind: TyKind.Unsupported, .. };
        }
        return TypeDesc { kind: TyKind.Slice, sym_id: etd.sym_id, elem_kind: etd.kind, is_ref: is_ref, is_const: is_const, .. };
    }
    return TypeDesc { kind: TyKind.Unsupported, .. };
}

fn parse_type_desc(db: const CompilerDb&, raw: const u8[:], file_id: i32 = -1) -> TypeDesc {
    var t = trim_ascii_ws(raw);
    if t.len == 0 || t == "void" {
        return prim_ty(TyKind.Void);
    }
    var is_const = false;
    if slice_starts_with(t, "const ") {
        is_const = true;
        t = trim_ascii_ws(t[6..]);
    }
    var is_ref = false;
    if slice_ends_with(t, "&") {
        is_ref = true;
        t = trim_ascii_ws(t[..dec_i64(t.len)]);
    }
    if slice_find(t, "?") >= 0 || slice_find(t, "<") >= 0 {
        return TypeDesc { kind: TyKind.Unsupported, .. };
    }
    if slice_find(t, "[") >= 0 {
        return parse_slice_or_buf_ty(db, t, is_const, is_ref, file_id);
    }
    let pk = ty_kind_from_prim_name(t);
    if pk != TyKind.Unknown {
        return TypeDesc { kind: pk, is_ref: is_ref, is_const: is_const, .. };
    }
    let sym = find_symbol_in_file(db, file_id, t);
    if sym >= 0 && sym < db.symbols.len {
        let sk = db.symbols[sym].kind;
        if sk == SymKind.StructSym {
            return TypeDesc { kind: TyKind.Struct, sym_id: sym, is_ref: is_ref, is_const: is_const, .. };
        }
        if sk == SymKind.EnumSym {
            return TypeDesc { kind: TyKind.Enum, sym_id: sym, is_ref: is_ref, is_const: is_const, .. };
        }
    }
    return TypeDesc { kind: TyKind.Unsupported, .. };
}

fn find_struct_field(db: const CompilerDb&, struct_sym: i32, field_name: const u8[:]) -> i32, TypeDesc {
    guard struct_sym >= 0 && struct_sym < db.symbols.len else { return -1, unknown_ty(); }
    let s_node = db.symbols[struct_sym].decl_node;
    guard s_node >= 0 && s_node < db.nodes.len else { return -1, unknown_ty(); }
    var f = db.nodes[s_node].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl {
            if trim_ascii_ws(text_of(db, db.nodes[f].span)) == field_name {
                return f, parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
            }
        }
        f = db.nodes[f].next;
    }
    return -1, unknown_ty();
}

fn enum_has_variant(db: const CompilerDb&, enum_sym: i32, vname: const u8[:]) -> bool {
    guard enum_sym >= 0 && enum_sym < db.symbols.len else { return false; }
    let e_node = db.symbols[enum_sym].decl_node;
    guard e_node >= 0 && e_node < db.nodes.len else { return false; }
    var f = db.nodes[e_node].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if trim_ascii_ws(text_of(db, db.nodes[f].span)) == vname {
            return true;
        }
        f = db.nodes[f].next;
    }
    return false;
}

fn parse_ret_type_list(
    db:        const CompilerDb&,
    ret_span:  Span,
    out_kinds: TyKind[>..]&,
    out_syms:  i32[>..]&,
    out_elems: TyKind[>..]&,
) {
    out_kinds.clear();
    out_syms.clear();
    out_elems.clear();
    let raw = trim_ascii_ws(text_of(db, ret_span));
    if raw.len == 0 || raw == "void" { return; }
    var rest = raw;
    for step in 16 {
        let part, tail, has_comma = split_at_str(rest, ",");
        let td = parse_type_desc(db, part, ret_span.file_id);
        out_kinds.push(td.kind);
        out_syms.push(td.sym_id);
        out_elems.push(td.elem_kind);
        if !has_comma { break; }
        rest = tail;
    }
}

fn find_fn_decl_by_name(db: const CompilerDb&, name: const u8[:]) -> i32 {
    let sym = find_symbol(db, name);
    if sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.FnSym {
        return db.symbols[sym].decl_node;
    }
    for i in db.symbols.len {
        if db.symbols[i].kind != SymKind.FnSym { continue; }
        if sym_matches_name(db, i as i32, name) {
            return db.symbols[i].decl_node;
        }
    }
    return -1;
}

fn find_fn_decl_in_file(db: const CompilerDb&, file_id: i32, name: const u8[:]) -> i32 {
    var resolved: u8[..256] = [];
    if resolve_ns_alias(db, file_id, name, resolved) {
        let sym = find_symbol(db, resolved[..]);
        if sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.FnSym {
            return db.symbols[sym].decl_node;
        }
        return -1;
    }
    return find_fn_decl_by_name(db, name);
}

fn find_local(db: const CompilerDb&, ctx: const TypeCtx&, name: const u8[:]) -> i32 {
    let n = ctx.locals.len;
    for step in n {
        let idx = sub_i64(dec_i64(n), step);
        if trim_ascii_ws(text_of(db, ctx.locals[idx].name)) == name {
            return idx as i32;
        }
    }
    return -1;
}

fn push_local(ctx: TypeCtx&, name: Span, ty: TypeDesc, is_var: bool, is_slice_alias: bool = false) {
    ctx.locals.push(ScopeEntry {
        name:           name,
        ty:             ty,
        depth:          ctx.cur_depth,
        is_var:         is_var,
        is_slice_alias: is_slice_alias,
    });
}

fn pop_scope(ctx: TypeCtx&, target_depth: i32) {
    for step in ctx.locals.len {
        guard ctx.locals.len > 0 else { break; }
        let top = dec_i64(ctx.locals.len);
        if ctx.locals[top].depth <= target_depth { break; }
        ctx.locals.pop();
    }
}

fn mark_coercion(db: CompilerDb&, node_id: i32, target: TyKind) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let cur = db.nodes[node_id].ty_kind;
    if cur == target || !is_int_ty(target) { return; }
    if cur == TyKind.IntLit {
        db.nodes[node_id].ty_kind = target;
        return;
    }
    if is_int_ty(cur) && can_implicitly_widen(cur, target) {
        db.nodes[node_id].coerce_ty = target;
    }
}

fn record_node_ty(db: CompilerDb&, node_id: i32, td: TypeDesc) -> TypeDesc {
    guard node_id >= 0 && node_id < db.nodes.len else { return td; }
    db.nodes[node_id].ty_kind = td.kind;
    db.nodes[node_id].ty_sym = td.sym_id;
    db.nodes[node_id].elem_ty = td.elem_kind;
    if td.is_buf {
        db.nodes[node_id].flags = db.nodes[node_id].flags | IDENT_FLAG_BUF;
    }
    return td;
}

fn infer_ident_ty(db: CompilerDb&, ctx: const TypeCtx&, node_id: i32) -> TypeDesc {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    if name.len >= 2 && name[0] == '"' {
        return record_node_ty(db, node_id, TypeDesc { kind: TyKind.ByteSlice, is_const: true, .. });
    }
    if slice_starts_with(name, "default<") && slice_ends_with(name, ">()") {
        let ty_txt = text_of(db, db.nodes[node_id].aux_span);
        if trim_ascii_ws(ty_txt).len > 0 {
            return record_node_ty(db, node_id, parse_type_desc(db, ty_txt));
        }
    }
    let lidx = find_local(db, ctx, name);
    if lidx >= 0 {
        return record_node_ty(db, node_id, ctx.locals[lidx].ty);
    }
    let sym = find_symbol_in_file(db, db.nodes[node_id].span.file_id, name);
    if sym >= 0 && sym < db.symbols.len {
        let sk = db.symbols[sym].kind;
        if sk == SymKind.ConstSym {
            let td = parse_type_desc(db, text_of(db, db.symbols[sym].type_span), db.symbols[sym].type_span.file_id);
            let res = if td.kind == TyKind.Void { prim_ty(TyKind.IntLit) } else { td };
            return record_node_ty(db, node_id, res);
        }
        if sk == SymKind.EnumSym {
            return record_node_ty(db, node_id, TypeDesc { kind: TyKind.Enum, sym_id: sym, .. });
        }
    }
    return record_node_ty(db, node_id, unknown_ty());
}

fn is_cmp_tok(op: u8) -> bool {
    if op == TOK_EQ || op == TOK_NE || op == TOK_LT || op == TOK_LE { return true; }
    return op == TOK_GT || op == TOK_GE;
}

fn infer_bin_expr(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, expected: TypeDesc) -> TypeDesc {
    let op = db.nodes[node_id].op_tok;
    let lhs = db.nodes[node_id].first;
    let rhs = if lhs >= 0 { db.nodes[lhs].next } else { -1 };
    if op == TOK_ANDAND || op == TOK_OROR {
        infer_expr(db, ctx, lhs, prim_ty(TyKind.Bool));
        infer_expr(db, ctx, rhs, prim_ty(TyKind.Bool));
        return record_node_ty(db, node_id, prim_ty(TyKind.Bool));
    }
    if op == TOK_SHL || op == TOK_SHR {
        let l_exp = if is_int_ty(expected.kind) { expected } else { unknown_ty() };
        let lt = infer_expr(db, ctx, lhs, l_exp);
        infer_expr(db, ctx, rhs, unknown_ty());
        let res_k = if lt.kind == TyKind.IntLit && is_int_ty(expected.kind) {
            mark_coercion(db, lhs, expected.kind);
            expected.kind
        } else {
            lt.kind
        };
        return record_node_ty(db, node_id, prim_ty(res_k));
    }
    let lt = infer_expr(db, ctx, lhs, unknown_ty());
    let rt = infer_expr(db, ctx, rhs, unknown_ty());
    if is_cmp_tok(op) {
        let uni = unify_bin_int(lt.kind, rt.kind);
        if is_int_ty(uni) {
            mark_coercion(db, lhs, uni);
            mark_coercion(db, rhs, uni);
        }
        return record_node_ty(db, node_id, prim_ty(TyKind.Bool));
    }
    let uni = unify_bin_int(lt.kind, rt.kind);
    if is_int_ty(uni) {
        mark_coercion(db, lhs, uni);
        mark_coercion(db, rhs, uni);
        return record_node_ty(db, node_id, prim_ty(uni));
    }
    if uni == TyKind.IntLit && is_int_ty(expected.kind) {
        return record_node_ty(db, node_id, prim_ty(TyKind.IntLit));
    }
    return record_node_ty(db, node_id, prim_ty(uni));
}

fn infer_call_args(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, fn_node: i32) {
    var arg_n = db.nodes[node_id].first;
    var param_n = if fn_node >= 0 { db.nodes[fn_node].first } else { -1 };
    for step in db.nodes.len {
        guard arg_n >= 0 && arg_n < db.nodes.len else { break; }
        var p_ty = unknown_ty();
        if fn_node >= 0 && param_n >= 0 && db.nodes[param_n].kind == AstKind.ParamDecl {
            p_ty = parse_type_desc(db, text_of(db, db.nodes[param_n].aux_span), db.nodes[param_n].aux_span.file_id);
            param_n = db.nodes[param_n].next;
        }
        let at = infer_expr(db, ctx, arg_n, p_ty);
        if is_int_ty(p_ty.kind) && is_int_or_lit(at.kind) {
            mark_coercion(db, arg_n, p_ty.kind);
        }
        if p_ty.is_ref && !p_ty.is_const && db.nodes[arg_n].kind == AstKind.Ident {
            let lidx = find_local(db, ctx, trim_ascii_ws(text_of(db, db.nodes[arg_n].span)));
            if lidx < 0 || !ctx.locals[lidx].is_var {
                db.nodes[arg_n].flags = db.nodes[arg_n].flags | IDENT_FLAG_IMMUT;
            }
        }
        arg_n = db.nodes[arg_n].next;
    }
}

fn infer_minmax_call(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, expected: TypeDesc) -> TypeDesc {
    let a0 = db.nodes[node_id].first;
    let a1 = if a0 >= 0 { db.nodes[a0].next } else { -1 };
    let lt = infer_expr(db, ctx, a0, expected);
    let rt = infer_expr(db, ctx, a1, expected);
    let uni = unify_bin_int(lt.kind, rt.kind);
    if is_int_ty(uni) {
        mark_coercion(db, a0, uni);
        mark_coercion(db, a1, uni);
        return record_node_ty(db, node_id, prim_ty(uni));
    }
    if uni == TyKind.IntLit && is_int_ty(expected.kind) {
        mark_coercion(db, a0, expected.kind);
        mark_coercion(db, a1, expected.kind);
        return record_node_ty(db, node_id, prim_ty(expected.kind));
    }
    return record_node_ty(db, node_id, prim_ty(uni));
}

fn infer_bit_builtin_call(db: CompilerDb&, ctx: TypeCtx&, node_id: i32) -> TypeDesc {
    let a0 = db.nodes[node_id].first;
    let at = infer_expr(db, ctx, a0, prim_ty(TyKind.U64));
    if (is_int_ty(at.kind) && !is_signed_ty(at.kind)) || at.kind == TyKind.IntLit {
        mark_coercion(db, a0, TyKind.U64);
    }
    return record_node_ty(db, node_id, prim_ty(TyKind.I64));
}

fn infer_call_expr(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, expected: TypeDesc) -> TypeDesc {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    if name == "assert" && db.nodes[node_id].kind == AstKind.CallExpr {
        infer_expr(db, ctx, db.nodes[node_id].first, prim_ty(TyKind.Bool));
        return record_node_ty(db, node_id, prim_ty(TyKind.Void));
    }
    if db.nodes[node_id].kind == AstKind.UfcsCallExpr && (name == "push" || name == "append" || name == "pop" || name == "clear" || name == "resize") {
        let recv = db.nodes[node_id].first;
        let arg0 = if recv >= 0 { db.nodes[recv].next } else { -1 };
        let rt = infer_expr(db, ctx, recv, unknown_ty());
        if rt.kind == TyKind.ByteBuf || (rt.kind == TyKind.Slice && rt.is_buf) {
            if name == "push" {
                let et = TypeDesc { kind: rt.elem_kind, sym_id: rt.sym_id, .. };
                let at = infer_expr(db, ctx, arg0, et);
                if is_int_ty(rt.elem_kind) && is_int_or_lit(at.kind) { mark_coercion(db, arg0, rt.elem_kind); }
            } else if name == "append" {
                infer_expr(db, ctx, arg0, unknown_ty());
            } else if name == "resize" {
                let at = infer_expr(db, ctx, arg0, prim_ty(TyKind.I64));
                if is_int_or_lit(at.kind) { mark_coercion(db, arg0, TyKind.I64); }
            }
            return record_node_ty(db, node_id, prim_ty(TyKind.Void));
        }
    }
    let fn_node = find_fn_decl_in_file(db, db.nodes[node_id].span.file_id, name);
    if fn_node < 0 && db.nodes[node_id].kind == AstKind.CallExpr {
        let argc = child_count(db, node_id);
        if is_minmax_builtin(name) && argc == 2 {
            return infer_minmax_call(db, ctx, node_id, expected);
        }
        if is_bit_builtin(name) && argc == 1 {
            return infer_bit_builtin_call(db, ctx, node_id);
        }
        if is_mulhi_u64_builtin(name) && argc == 2 {
            let a0 = db.nodes[node_id].first;
            let a1 = if a0 >= 0 { db.nodes[a0].next } else { -1 };
            let t0 = infer_expr(db, ctx, a0, prim_ty(TyKind.U64));
            let t1 = infer_expr(db, ctx, a1, prim_ty(TyKind.U64));
            if is_int_or_lit(t0.kind) { mark_coercion(db, a0, TyKind.U64); }
            if is_int_or_lit(t1.kind) { mark_coercion(db, a1, TyKind.U64); }
            return record_node_ty(db, node_id, prim_ty(TyKind.U64));
        }
        if is_read_u64le_builtin(name) && argc == 2 {
            let a0 = db.nodes[node_id].first;
            let a1 = if a0 >= 0 { db.nodes[a0].next } else { -1 };
            infer_expr(db, ctx, a0, unknown_ty());
            let t1 = infer_expr(db, ctx, a1, prim_ty(TyKind.I64));
            if is_int_or_lit(t1.kind) { mark_coercion(db, a1, TyKind.I64); }
            return record_node_ty(db, node_id, prim_ty(TyKind.U64));
        }
    }
    infer_call_args(db, ctx, node_id, fn_node);
    if fn_node < 0 {
        return record_node_ty(db, node_id, unknown_ty());
    }
    var rks:     TyKind[>..] = [];
    var rsyms:   i32[>..]    = [];
    var r_elems: TyKind[>..] = [];
    parse_ret_type_list(db, db.nodes[fn_node].aux_span, rks, rsyms, r_elems);
    if rks.len == 0 {
        return record_node_ty(db, node_id, prim_ty(TyKind.Void));
    }
    return record_node_ty(db, node_id, TypeDesc { kind: rks[0], sym_id: rsyms[0], elem_kind: r_elems[0], .. });
}

fn infer_field_expr(db: CompilerDb&, ctx: TypeCtx&, node_id: i32) -> TypeDesc {
    let base = db.nodes[node_id].first;
    let fname = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
    if base >= 0 && db.nodes[base].kind == AstKind.Ident {
        let bname = trim_ascii_ws(text_of(db, db.nodes[base].span));
        let bsym = find_symbol_in_file(db, db.nodes[base].span.file_id, bname);
        if bsym >= 0 && db.symbols[bsym].kind == SymKind.EnumSym && enum_has_variant(db, bsym, fname) {
            record_node_ty(db, base, TypeDesc { kind: TyKind.Enum, sym_id: bsym, .. });
            return record_node_ty(db, node_id, TypeDesc { kind: TyKind.Enum, sym_id: bsym, .. });
        }
    }
    let bt = infer_expr(db, ctx, base, unknown_ty());
    if is_slice_or_buf_ty(bt.kind) && fname == "len" {
        return record_node_ty(db, node_id, prim_ty(TyKind.I64));
    }
    if bt.kind == TyKind.Struct {
        let _, ftd = find_struct_field(db, bt.sym_id, fname);
        return record_node_ty(db, node_id, ftd);
    }
    return record_node_ty(db, node_id, unknown_ty());
}

fn infer_struct_lit(db: CompilerDb&, ctx: TypeCtx&, node_id: i32) -> TypeDesc {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let sym = find_symbol_in_file(db, db.nodes[node_id].span.file_id, name);
    guard sym >= 0 && db.symbols[sym].kind == SymKind.StructSym else {
        return record_node_ty(db, node_id, unknown_ty());
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.FieldDecl {
            let fname = trim_ascii_ws(text_of(db, db.nodes[child].span));
            let _, ftd = find_struct_field(db, sym, fname);
            let val_n = db.nodes[child].first;
            let vt = infer_expr(db, ctx, val_n, ftd);
            if is_int_ty(ftd.kind) && is_int_or_lit(vt.kind) {
                mark_coercion(db, val_n, ftd.kind);
            }
        }
        child = db.nodes[child].next;
    }
    return record_node_ty(db, node_id, TypeDesc { kind: TyKind.Struct, sym_id: sym, .. });
}

fn infer_if_expr(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, expected: TypeDesc) -> TypeDesc {
    let cond_n = db.nodes[node_id].first;
    let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
    infer_expr(db, ctx, cond_n, prim_ty(TyKind.Bool));
    let then_ret = then_n >= 0 && db.nodes[then_n].kind == AstKind.ReturnStmt;
    let else_ret = else_n >= 0 && db.nodes[else_n].kind == AstKind.ReturnStmt;
    if then_ret { type_return_stmt(db, ctx, then_n); }
    if else_ret { type_return_stmt(db, ctx, else_n); }
    if then_ret && !else_ret {
        let et = infer_expr(db, ctx, else_n, expected);
        if is_int_ty(expected.kind) && is_int_or_lit(et.kind) {
            mark_coercion(db, else_n, expected.kind);
            return record_node_ty(db, node_id, expected);
        }
        return record_node_ty(db, node_id, et);
    }
    if else_ret && !then_ret {
        let tt = infer_expr(db, ctx, then_n, expected);
        if is_int_ty(expected.kind) && is_int_or_lit(tt.kind) {
            mark_coercion(db, then_n, expected.kind);
            return record_node_ty(db, node_id, expected);
        }
        return record_node_ty(db, node_id, tt);
    }
    let tt = infer_expr(db, ctx, then_n, expected);
    let et = infer_expr(db, ctx, else_n, expected);
    let uni = unify_bin_int(tt.kind, et.kind);
    if is_int_ty(uni) {
        mark_coercion(db, then_n, uni);
        mark_coercion(db, else_n, uni);
        return record_node_ty(db, node_id, prim_ty(uni));
    }
    if tt.kind != TyKind.Unknown {
        return record_node_ty(db, node_id, tt);
    }
    return record_node_ty(db, node_id, et);
}

fn infer_slice_expr(db: CompilerDb&, ctx: TypeCtx&, node_id: i32) -> TypeDesc {
    let flags = db.nodes[node_id].flags;
    let base = db.nodes[node_id].first;
    let bt = infer_expr(db, ctx, base, unknown_ty());
    var cur = if base >= 0 { db.nodes[base].next } else { -1 };
    for step in 2 {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let it = infer_expr(db, ctx, cur, prim_ty(TyKind.I64));
        if is_int_or_lit(it.kind) { mark_coercion(db, cur, TyKind.I64); }
        cur = db.nodes[cur].next;
    }
    if (flags & SLICE_FLAG_COLON) == 0 && is_slice_or_buf_ty(bt.kind) {
        if bt.kind == TyKind.Slice {
            return record_node_ty(db, node_id, TypeDesc { kind: TyKind.Slice, sym_id: bt.sym_id, elem_kind: bt.elem_kind, is_const: bt.is_const, .. });
        }
        return record_node_ty(db, node_id, TypeDesc { kind: TyKind.ByteSlice, elem_kind: TyKind.U8, is_const: bt.is_const, .. });
    }
    return record_node_ty(db, node_id, unknown_ty());
}

fn infer_match_expr(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, expected: TypeDesc) -> TypeDesc {
    let scrut = db.nodes[node_id].first;
    infer_expr(db, ctx, scrut, unknown_ty());
    var arm = if scrut >= 0 { db.nodes[scrut].next } else { -1 };
    var res = unknown_ty();
    for step in db.nodes.len {
        guard arm >= 0 && arm < db.nodes.len else { break; }
        let body = db.nodes[arm].first;
        if body >= 0 && db.nodes[body].kind != AstKind.Block {
            let at = infer_expr(db, ctx, body, expected);
            if res.kind == TyKind.Unknown {
                res = at;
            } else if is_int_or_lit(res.kind) && is_int_or_lit(at.kind) {
                let uni = unify_bin_int(res.kind, at.kind);
                if uni != TyKind.Unknown { res = prim_ty(uni); }
            }
        }
        arm = db.nodes[arm].next;
    }
    let target = if is_int_ty(expected.kind) && is_int_or_lit(res.kind) {
        expected.kind
    } else if is_int_ty(res.kind) {
        res.kind
    } else {
        TyKind.Unknown
    };
    if target != TyKind.Unknown {
        var a2 = if scrut >= 0 { db.nodes[scrut].next } else { -1 };
        for step in db.nodes.len {
            guard a2 >= 0 && a2 < db.nodes.len else { break; }
            let body = db.nodes[a2].first;
            if body >= 0 && db.nodes[body].kind != AstKind.Block {
                mark_coercion(db, body, target);
            }
            a2 = db.nodes[a2].next;
        }
        res = prim_ty(target);
    }
    return record_node_ty(db, node_id, res);
}

recursive fn infer_expr(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, expected: TypeDesc) -> TypeDesc {
    guard node_id >= 0 && node_id < db.nodes.len else { return unknown_ty(); }
    let k = db.nodes[node_id].kind;
    if k == AstKind.IntLit || k == AstKind.CharLit {
        let rk = if is_int_ty(expected.kind) { expected.kind } else { TyKind.IntLit };
        return record_node_ty(db, node_id, prim_ty(rk));
    }
    if k == AstKind.BoolLit { return record_node_ty(db, node_id, prim_ty(TyKind.Bool)); }
    if k == AstKind.ArrayLit {
        if db.nodes[node_id].first >= 0 {
            let elem_td = if expected.kind == TyKind.ByteSlice || expected.kind == TyKind.ByteBuf {
                prim_ty(TyKind.U8)
            } else if expected.kind == TyKind.Slice {
                TypeDesc { kind: expected.elem_kind, sym_id: expected.sym_id, .. }
            } else {
                unknown_ty()
            };
            if (db.nodes[node_id].flags & ARRAY_LIT_FLAG_REPEAT) != 0 {
                let val_n = db.nodes[node_id].first;
                let cnt_n = if val_n >= 0 { db.nodes[val_n].next } else { -1 };
                let vt = infer_expr(db, ctx, val_n, elem_td);
                if is_int_ty(elem_td.kind) && is_int_or_lit(vt.kind) {
                    mark_coercion(db, val_n, elem_td.kind);
                }
                infer_expr(db, ctx, cnt_n, unknown_ty());
            } else {
                var cur = db.nodes[node_id].first;
                for step in db.nodes.len {
                    guard cur >= 0 && cur < db.nodes.len else { break; }
                    let ct = infer_expr(db, ctx, cur, elem_td);
                    if is_int_ty(elem_td.kind) && is_int_or_lit(ct.kind) {
                        mark_coercion(db, cur, elem_td.kind);
                    }
                    cur = db.nodes[cur].next;
                }
            }
        }
        return record_node_ty(db, node_id, expected);
    }
    if k == AstKind.Ident { return infer_ident_ty(db, ctx, node_id); }
    if k == AstKind.UnaryExpr {
        let op = db.nodes[node_id].op_tok;
        let sub_exp = if op == TOK_BANG { prim_ty(TyKind.Bool) } else { expected };
        let st = infer_expr(db, ctx, db.nodes[node_id].first, sub_exp);
        let rk = if op == TOK_BANG { TyKind.Bool } else { st.kind };
        return record_node_ty(db, node_id, prim_ty(rk));
    }
    if k == AstKind.BinaryExpr { return infer_bin_expr(db, ctx, node_id, expected); }
    if k == AstKind.CastExpr {
        infer_expr(db, ctx, db.nodes[node_id].first, unknown_ty());
        let td = parse_type_desc(db, text_of(db, db.nodes[node_id].aux_span), db.nodes[node_id].aux_span.file_id);
        return record_node_ty(db, node_id, td);
    }
    if k == AstKind.IfExpr { return infer_if_expr(db, ctx, node_id, expected); }
    if k == AstKind.MatchStmt { return infer_match_expr(db, ctx, node_id, expected); }
    if k == AstKind.FieldExpr { return infer_field_expr(db, ctx, node_id); }
    if k == AstKind.IndexExpr {
        let base = db.nodes[node_id].first;
        let idx = if base >= 0 { db.nodes[base].next } else { -1 };
        let bt = infer_expr(db, ctx, base, unknown_ty());
        let it = infer_expr(db, ctx, idx, prim_ty(TyKind.I64));
        if is_int_or_lit(it.kind) { mark_coercion(db, idx, TyKind.I64); }
        if bt.kind == TyKind.Slice {
            let ek = bt.elem_kind;
            if ek == TyKind.ByteSlice {
                return record_node_ty(db, node_id, TypeDesc { kind: TyKind.ByteSlice, elem_kind: TyKind.U8, is_const: true, .. });
            }
            return record_node_ty(db, node_id, TypeDesc { kind: ek, sym_id: bt.sym_id, .. });
        }
        return record_node_ty(db, node_id, prim_ty(TyKind.U8));
    }
    if k == AstKind.SliceExpr { return infer_slice_expr(db, ctx, node_id); }
    if k == AstKind.StructLit { return infer_struct_lit(db, ctx, node_id); }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr { return infer_call_expr(db, ctx, node_id, expected); }
    return record_node_ty(db, node_id, unknown_ty());
}

fn type_let_multi(db: CompilerDb&, ctx: TypeCtx&, lhs_span: Span, rhs_id: i32) {
    guard rhs_id >= 0 && (db.nodes[rhs_id].kind == AstKind.CallExpr || db.nodes[rhs_id].kind == AstKind.UfcsCallExpr) else {
        return;
    }
    let rhs_name = trim_ascii_ws(text_of(db, db.nodes[rhs_id].span));
    let fn_node = find_fn_decl_in_file(db, db.nodes[rhs_id].span.file_id, rhs_name);
    var rks:     TyKind[>..] = [];
    var rsyms:   i32[>..]    = [];
    var r_elems: TyKind[>..] = [];
    if fn_node >= 0 {
        parse_ret_type_list(db, db.nodes[fn_node].aux_span, rks, rsyms, r_elems);
    } else if is_read_u64le_builtin(rhs_name) {
        rks.push(TyKind.U64); rsyms.push(-1); r_elems.push(TyKind.Unknown);
        rks.push(TyKind.Bool); rsyms.push(-1); r_elems.push(TyKind.Unknown);
    }
    let raw = trim_ascii_ws(text_of(db, lhs_span));
    var rest = raw;
    var at_off = lhs_span.at;
    for idx in 16 {
        let part, tail, has_comma = split_at_str(rest, ",");
        let sp = Span { file_id: lhs_span.file_id, at: at_off, len: part.len as i32, line: lhs_span.line, col: lhs_span.col };
        let td = if idx < rks.len {
            TypeDesc { kind: rks[idx], sym_id: rsyms[idx], elem_kind: r_elems[idx], .. }
        } else {
            unknown_ty()
        };
        push_local(ctx, sp, td, false);
        if !has_comma { break; }
        at_off = add_i32(at_off, add_i32(part.len as i32, 1));
        rest = tail;
    }
}

fn type_let_stmt(db: CompilerDb&, ctx: TypeCtx&, node_id: i32) {
    let lhs_span = db.nodes[node_id].span;
    let ty_span = db.nodes[node_id].aux_span;
    let rhs_id = db.nodes[node_id].first;
    let has_ann = trim_ascii_ws(text_of(db, ty_span)).len > 0;
    let ann_ty = if has_ann { parse_type_desc(db, text_of(db, ty_span), ty_span.file_id) } else { unknown_ty() };
    let rt = infer_expr(db, ctx, rhs_id, ann_ty);
    if has_ann && (ann_ty.kind == TyKind.ByteBuf || ann_ty.is_buf) && rhs_id >= 0 {
        let rk = db.nodes[rhs_id].kind;
        let rs = trim_ascii_ws(text_of(db, db.nodes[rhs_id].span));
        if (rk == AstKind.Ident && rs == "[]") || (rk == AstKind.ArrayLit && rs.len == 0) {
            record_node_ty(db, rhs_id, ann_ty);
        }
    }
    if has_ann && is_int_ty(ann_ty.kind) && is_int_or_lit(rt.kind) {
        mark_coercion(db, rhs_id, ann_ty.kind);
    }
    let lhs_raw = trim_ascii_ws(text_of(db, lhs_span));
    if slice_find(lhs_raw, ",") >= 0 {
        type_let_multi(db, ctx, lhs_span, rhs_id);
        return;
    }
    let final_ty = if has_ann {
        ann_ty
    } else if rt.kind == TyKind.IntLit {
        prim_ty(TyKind.I64)
    } else {
        rt
    };
    db.nodes[node_id].ty_kind = final_ty.kind;
    db.nodes[node_id].ty_sym = final_ty.sym_id;
    db.nodes[node_id].elem_ty = final_ty.elem_kind;
    var is_alias = false;
    if rhs_id >= 0 {
        let rk = db.nodes[rhs_id].kind;
        if rk == AstKind.SliceExpr {
            is_alias = true;
        } else if rk == AstKind.Ident {
            let ri = find_local(db, ctx, trim_ascii_ws(text_of(db, db.nodes[rhs_id].span)));
            if ri >= 0 && ctx.locals[ri].is_slice_alias { is_alias = true; }
        }
    }
    push_local(ctx, lhs_span, final_ty, db.nodes[node_id].op_tok == TOK_VAR, is_alias);
}

fn type_field_assign_stmt(
    db:      CompilerDb&,
    ctx:     TypeCtx&,
    node_id: i32,
    lhs:     const u8[:],
    op:      u8,
    rhs:     i32,
) {
    let base_raw, field_raw, _ = split_at_str(lhs, ".");
    let valid_shape = slice_find(lhs, "[") < 0 && slice_find(lhs, ",") < 0 && slice_find(field_raw, ".") < 0;
    let base = trim_ascii_ws(base_raw);
    let field = trim_ascii_ws(field_raw);
    let lidx = if valid_shape { find_local(db, ctx, base) } else { -1 };
    let ok_base = lidx >= 0 && ctx.locals[lidx].is_var && ctx.locals[lidx].ty.kind == TyKind.Struct;
    let struct_sym = if ok_base { ctx.locals[lidx].ty.sym_id } else { -1 };
    var f_node: i32 = -1;
    var ftd = unknown_ty();
    if ok_base {
        f_node, ftd = find_struct_field(db, struct_sym, field);
    }
    let ok_field = f_node >= 0 && ftd.kind != TyKind.Unsupported && ftd.kind != TyKind.Unknown;
    if ok_field {
        db.nodes[node_id].flags = db.nodes[node_id].flags | ASSIGN_FLAG_FIELD;
        db.nodes[node_id].ty_kind = ftd.kind;
        db.nodes[node_id].ty_sym = struct_sym;
    } else {
        db.nodes[node_id].ty_kind = TyKind.Unsupported;
    }
    if rhs < 0 { return; }
    if op == TOK_SHLEQ || op == TOK_SHREQ {
        infer_expr(db, ctx, rhs, unknown_ty());
        return;
    }
    let exp = if ok_field { ftd } else { unknown_ty() };
    let rt = infer_expr(db, ctx, rhs, exp);
    if ok_field && is_int_ty(ftd.kind) && is_int_or_lit(rt.kind) {
        mark_coercion(db, rhs, ftd.kind);
    }
}

fn type_index_assign_stmt(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, op: u8, rhs: i32) {
    let base = if rhs >= 0 { db.nodes[rhs].next } else { -1 };
    let idx = if base >= 0 { db.nodes[base].next } else { -1 };
    guard base >= 0 && idx >= 0 else {
        db.nodes[node_id].ty_kind = TyKind.Unsupported;
        return;
    }
    let bt = infer_expr(db, ctx, base, unknown_ty());
    let it = infer_expr(db, ctx, idx, prim_ty(TyKind.I64));
    if is_int_or_lit(it.kind) { mark_coercion(db, idx, TyKind.I64); }
    let ok_base = (bt.kind == TyKind.ByteBuf || bt.kind == TyKind.ByteSlice || bt.kind == TyKind.Slice) && !bt.is_const;
    var is_alias = false;
    if db.nodes[base].kind == AstKind.Ident {
        let bi = find_local(db, ctx, trim_ascii_ws(text_of(db, db.nodes[base].span)));
        if bi >= 0 && ctx.locals[bi].is_slice_alias { is_alias = true; }
    }
    if !ok_base || is_alias || op != TOK_ASSIGN {
        db.nodes[node_id].ty_kind = TyKind.Unsupported;
        return;
    }
    let elem_td = if bt.kind == TyKind.Slice {
        TypeDesc { kind: bt.elem_kind, sym_id: bt.sym_id, .. }
    } else {
        prim_ty(TyKind.U8)
    };
    db.nodes[node_id].ty_kind = elem_td.kind;
    db.nodes[node_id].ty_sym = elem_td.sym_id;
    if rhs >= 0 {
        let rt = infer_expr(db, ctx, rhs, elem_td);
        if is_int_ty(elem_td.kind) && is_int_or_lit(rt.kind) {
            mark_coercion(db, rhs, elem_td.kind);
        }
    }
}

fn type_assign_stmt(db: CompilerDb&, ctx: TypeCtx&, node_id: i32) {
    let lhs = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let op = db.nodes[node_id].op_tok;
    let rhs = db.nodes[node_id].first;
    if (db.nodes[node_id].flags & ASSIGN_FLAG_INDEX) != 0 {
        type_index_assign_stmt(db, ctx, node_id, op, rhs);
        return;
    }
    if slice_find(lhs, ".") >= 0 {
        type_field_assign_stmt(db, ctx, node_id, lhs, op, rhs);
        return;
    }
    let lidx = find_local(db, ctx, lhs);
    if slice_find(lhs, ",") < 0 && ((lidx >= 0 && !ctx.locals[lidx].is_var) || (lidx < 0 && find_symbol(db, lhs) >= 0)) {
        db.nodes[node_id].flags = db.nodes[node_id].flags | ASSIGN_FLAG_IMMUT;
    }
    let lty = if lidx >= 0 { ctx.locals[lidx].ty } else { unknown_ty() };
    db.nodes[node_id].ty_kind = lty.kind;
    if rhs < 0 { return; }
    if op == TOK_SHLEQ || op == TOK_SHREQ {
        infer_expr(db, ctx, rhs, unknown_ty());
        return;
    }
    let rt = infer_expr(db, ctx, rhs, lty);
    if is_int_ty(lty.kind) && is_int_or_lit(rt.kind) {
        mark_coercion(db, rhs, lty.kind);
    }
}

fn type_return_stmt(db: CompilerDb&, ctx: TypeCtx&, node_id: i32) {
    var cur = db.nodes[node_id].first;
    for idx in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let exp = if idx < ctx.ret_kinds.len {
            TypeDesc { kind: ctx.ret_kinds[idx], sym_id: ctx.ret_syms[idx], elem_kind: ctx.ret_elems[idx], .. }
        } else {
            unknown_ty()
        };
        let rt = infer_expr(db, ctx, cur, exp);
        if is_int_ty(exp.kind) && is_int_or_lit(rt.kind) {
            mark_coercion(db, cur, exp.kind);
        }
        cur = db.nodes[cur].next;
    }
}

recursive fn type_for_stmt(db: CompilerDb&, ctx: TypeCtx&, node_id: i32) {
    let flags = db.nodes[node_id].flags;
    if (flags & FOR_FLAG_CONST) != 0 { return; }
    let saved = ctx.cur_depth;
    ctx.cur_depth = inc_i32(ctx.cur_depth);
    var v_ty = prim_ty(TyKind.I64);
    var body: i32 = -1;
    if (flags & FOR_FLAG_TWO_ARG) != 0 {
        let lo = db.nodes[node_id].first;
        let hi = if lo >= 0 { db.nodes[lo].next } else { -1 };
        body = if hi >= 0 { db.nodes[hi].next } else { -1 };
        let lt = infer_expr(db, ctx, lo, unknown_ty());
        let ht = infer_expr(db, ctx, hi, unknown_ty());
        let uni = unify_bin_int(lt.kind, ht.kind);
        if is_int_ty(uni) {
            mark_coercion(db, lo, uni);
            mark_coercion(db, hi, uni);
            v_ty = prim_ty(uni);
        } else if uni == TyKind.IntLit {
            v_ty = prim_ty(TyKind.I64);
        }
    } else {
        let iter = db.nodes[node_id].first;
        body = if iter >= 0 { db.nodes[iter].next } else { -1 };
        let it = infer_expr(db, ctx, iter, unknown_ty());
        if is_slice_or_buf_ty(it.kind) {
            db.nodes[node_id].flags = db.nodes[node_id].flags | FOR_FLAG_ELEM;
            v_ty = if it.kind == TyKind.Slice {
                TypeDesc { kind: it.elem_kind, sym_id: it.sym_id, .. }
            } else {
                prim_ty(TyKind.U8)
            };
        } else {
            db.nodes[node_id].flags = db.nodes[node_id].flags | FOR_FLAG_RANGE;
            v_ty = if is_int_ty(it.kind) { it } else { prim_ty(TyKind.I64) };
        }
    }
    let var_name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let braw, iraw, has_comma = split_at_str(var_name, ",");
    if has_comma && (db.nodes[node_id].flags & FOR_FLAG_ELEM) != 0 && slice_find(iraw, ",") < 0 {
        db.nodes[node_id].flags = db.nodes[node_id].flags | FOR_FLAG_ELEM_IDX;
        var bclean = trim_ascii_ws(braw);
        if bclean.len > 1 && bclean[0] == '&' { bclean = trim_ascii_ws(bclean[1..]); }
        let bsp = put_text(db, bclean);
        let isp = put_text(db, trim_ascii_ws(iraw));
        db.nodes[node_id].ty_kind = v_ty.kind;
        db.nodes[node_id].ty_sym = v_ty.sym_id;
        push_local(ctx, bsp, v_ty, false);
        push_local(ctx, isp, prim_ty(TyKind.I64), false);
    } else {
        let vname, vtype, has_col = split_at_str(var_name, ":");
        if has_col {
            v_ty = parse_type_desc(db, vtype);
        }
        var vclean = trim_ascii_ws(vname);
        if vclean.len > 1 && vclean[0] == '&' { vclean = trim_ascii_ws(vclean[1..]); }
        let vsp = put_text(db, vclean);
        db.nodes[node_id].ty_kind = v_ty.kind;
        db.nodes[node_id].ty_sym = v_ty.sym_id;
        push_local(ctx, vsp, v_ty, false);
    }
    type_block(db, ctx, body);
    pop_scope(ctx, saved);
    ctx.cur_depth = saved;
}

recursive fn type_stmt(db: CompilerDb&, ctx: TypeCtx&, node_id: i32) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.LetDecl { type_let_stmt(db, ctx, node_id); return; }
    if k == AstKind.AssignStmt { type_assign_stmt(db, ctx, node_id); return; }
    if k == AstKind.ReturnStmt { type_return_stmt(db, ctx, node_id); return; }
    if k == AstKind.ForStmt { type_for_stmt(db, ctx, node_id); return; }
    if k == AstKind.IfStmt {
        let cond_n = db.nodes[node_id].first;
        let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
        infer_expr(db, ctx, cond_n, prim_ty(TyKind.Bool));
        type_block(db, ctx, then_n);
        if else_n >= 0 {
            if db.nodes[else_n].kind == AstKind.IfStmt { type_stmt(db, ctx, else_n); }
            else { type_block(db, ctx, else_n); }
        }
        return;
    }
    if k == AstKind.GuardStmt {
        let cond_n = db.nodes[node_id].first;
        let else_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        infer_expr(db, ctx, cond_n, prim_ty(TyKind.Bool));
        type_block(db, ctx, else_n);
        return;
    }
    if k == AstKind.DeferStmt {
        type_block(db, ctx, db.nodes[node_id].first);
        return;
    }
    if k == AstKind.WhileStmt {
        let cond_n = db.nodes[node_id].first;
        let body_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        infer_expr(db, ctx, cond_n, prim_ty(TyKind.Bool));
        type_block(db, ctx, body_n);
        return;
    }
    if k == AstKind.LoopStmt { type_block(db, ctx, db.nodes[node_id].first); return; }
    if k == AstKind.MatchStmt {
        let scrut = db.nodes[node_id].first;
        infer_expr(db, ctx, scrut, unknown_ty());
        var arm = if scrut >= 0 { db.nodes[scrut].next } else { -1 };
        for step in db.nodes.len {
            guard arm >= 0 && arm < db.nodes.len else { break; }
            let body = db.nodes[arm].first;
            if body >= 0 && db.nodes[body].kind == AstKind.Block { type_block(db, ctx, body); }
            else { infer_expr(db, ctx, body, unknown_ty()); }
            arm = db.nodes[arm].next;
        }
        return;
    }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        infer_call_expr(db, ctx, node_id, unknown_ty());
    }
}

recursive fn type_block(db: CompilerDb&, ctx: TypeCtx&, block_id: i32) {
    guard block_id >= 0 && block_id < db.nodes.len else { return; }
    let saved = ctx.cur_depth;
    ctx.cur_depth = inc_i32(ctx.cur_depth);
    var cur = db.nodes[block_id].first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        type_stmt(db, ctx, cur);
        cur = db.nodes[cur].next;
    }
    pop_scope(ctx, saved);
    ctx.cur_depth = saved;
}

fn type_check_function(db: CompilerDb&, fn_node: i32) {
    var locals:  ScopeEntry[>..] = [];
    var rks:     TyKind[>..]     = [];
    var rsyms:   i32[>..]        = [];
    var r_elems: TyKind[>..]     = [];
    var ctx = TypeCtx { locals: locals, ret_kinds: rks, ret_syms: rsyms, ret_elems: r_elems, cur_depth: 0 };
    parse_ret_type_list(db, db.nodes[fn_node].aux_span, ctx.ret_kinds, ctx.ret_syms, ctx.ret_elems);
    var child = db.nodes[fn_node].first;
    var body_n: i32 = -1;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            let td = parse_type_desc(db, text_of(db, db.nodes[child].aux_span));
            db.nodes[child].ty_kind = td.kind;
            db.nodes[child].ty_sym = td.sym_id;
            let p_mut = !td.is_const && (td.is_ref || td.kind == TyKind.ByteSlice || td.kind == TyKind.Slice);
            push_local(ctx, db.nodes[child].span, td, p_mut);
        } else if db.nodes[child].kind == AstKind.Block {
            body_n = child;
        }
        child = db.nodes[child].next;
    }
    type_block(db, ctx, body_n);
}

fn type_check_const_and_struct(db: CompilerDb&, cur: i32) {
    var locals:  ScopeEntry[>..] = [];
    var rks:     TyKind[>..]     = [];
    var rsyms:   i32[>..]        = [];
    var r_elems: TyKind[>..]     = [];
    var ctx = TypeCtx { locals: locals, ret_kinds: rks, ret_syms: rsyms, ret_elems: r_elems, cur_depth: 0 };
    let k = db.nodes[cur].kind;
    if k == AstKind.ConstDecl {
        let rhs = db.nodes[cur].first;
        guard rhs >= 0 else { return; }
        let td = parse_type_desc(db, text_of(db, db.nodes[cur].aux_span));
        let exp = if td.kind == TyKind.Void { unknown_ty() } else { td };
        let rt = infer_expr(db, ctx, rhs, exp);
        if is_int_ty(exp.kind) && is_int_or_lit(rt.kind) {
            mark_coercion(db, rhs, exp.kind);
        }
        return;
    }
    if k == AstKind.StructDecl {
        var f = db.nodes[cur].first;
        for step in db.nodes.len {
            guard f >= 0 && f < db.nodes.len else { break; }
            if db.nodes[f].kind == AstKind.FieldDecl && db.nodes[f].first >= 0 {
                let ftd = parse_type_desc(db, text_of(db, db.nodes[f].aux_span));
                let rt = infer_expr(db, ctx, db.nodes[f].first, ftd);
                if is_int_ty(ftd.kind) && is_int_or_lit(rt.kind) {
                    mark_coercion(db, db.nodes[f].first, ftd.kind);
                }
            }
            f = db.nodes[f].next;
        }
    }
}

fn type_check_all_functions(db: CompilerDb&) {
    for fi in db.files.len {
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            let k = db.nodes[cur].kind;
            if k == AstKind.ConstDecl || k == AstKind.StructDecl {
                type_check_const_and_struct(db, cur);
            }
            cur = db.nodes[cur].next;
        }
    }
    for fi in db.files.len {
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            if db.nodes[cur].kind == AstKind.FnDecl {
                type_check_function(db, cur);
            }
            cur = db.nodes[cur].next;
        }
    }
}
