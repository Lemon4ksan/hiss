// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Goose expression/statement type inference, §6.1 operand unification,
// §6.3 implicit widening coercion annotation, and extended type parsing.

import std;
import model.db;
import frontend.hir;

struct TypeDesc {
    kind:         TyKind    = TyKind.Unknown,
    sym_id:       i32       = -1,
    elem_kind:    TyKind    = TyKind.Unknown,
    is_ref:       bool      = false,
    is_const:     bool      = false,
    is_buf:       bool      = false,
    array_kind:   ArrayKind = ArrayKind.None,
    static_len:   i32       = -1,
    elem_const:   bool      = false,
    ty_param_idx: i16       = -1,
}

struct ScopeEntry {
    name:           Span,
    ty:             TypeDesc,
    depth:          i32  = 0,
    is_var:         bool = false,
    is_slice_alias: bool = false,
    alias_root:     i32  = -1,
}

struct TypeCtx {
    locals:    ScopeEntry[>..]&,
    ret_kinds: TyKind[>..]&,
    ret_syms:  i32[>..]&,
    ret_elems: TyKind[>..]&,
    cur_depth: i32 = 0,
    file_id:   i32 = -1,
    fn_node:   i32 = -1,
}

fn unknown_ty() -> TypeDesc {
    return TypeDesc { .. };
}

fn prim_ty(k: TyKind) -> TypeDesc {
    return TypeDesc { kind: k, .. };
}

fn parse_uint_dim(s: const u8[:]) -> i32 {
    let t = trim_ascii_ws(s);
    guard t.len > 0 else { return -1; }
    var acc:    i64 = 0;
    var digits: i32 = 0;
    for b in t {
        if b == '_' { continue; }
        guard b >= '0' && b <= '9' else { return -1; }
        acc = acc * 10 + (b - '0');
        guard acc <= 2147483647 else { return -1; }
        digits = inc_i32(digits);
    }
    return if digits > 0 { acc as i32 } else { -1 };
}

fn resolve_dim_value(db: const CompilerDb&, dim_raw: const u8[:], file_id: i32) -> i32 {
    let lit = parse_uint_dim(dim_raw);
    if lit >= 0 { return lit; }
    let t = trim_ascii_ws(dim_raw);
    guard t.len > 0 else { return -1; }
    let sym = find_symbol_in_file(db, file_id, t);
    if sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym {
        if db.symbols[sym].has_const && db.symbols[sym].is_const_global && db.symbols[sym].const_val <= 2147483647 {
            return db.symbols[sym].const_val as i32;
        }
    }
    return -1;
}

fn unwrap_outer_parens(raw: const u8[:]) -> const u8[:] {
    let t = trim_ascii_ws(raw);
    guard t.len >= 2 && t[0] == '(' && t[dec_i64(t.len)] == ')' else { return t; }
    var depth: i32 = 0;
    for i in t.len {
        let b = t[i];
        if b == '(' { depth = inc_i32(depth); }
        else if b == ')' {
            depth = dec_i32(depth);
            if depth == 0 && i < dec_i64(t.len) { return t; }
        }
    }
    return trim_ascii_ws(t[1..dec_i64(t.len)]);
}

fn strip_rel_ref_or_ref(raw: const u8[:]) -> const u8[:], bool {
    var s = trim_ascii_ws(raw);
    if slice_ends_with(s, "&") && s.len > 1 {
        return trim_ascii_ws(s[..dec_i64(s.len)]), true;
    }
    let rel = slice_find(s, "&<");
    if rel > 0 && slice_ends_with(s, ">") {
        return trim_ascii_ws(s[..rel]), true;
    }
    return s, false;
}

fn split_array_type_pure(raw: const u8[:]) -> ArrayKind, const u8[:], const u8[:] {
    let inner = unwrap_outer_parens(raw);
    guard slice_ends_with(inner, "]") else { return ArrayKind.None, inner, ""; }
    let lb = find_outer_bracket(inner);
    guard lb > 0 && inc_i64(lb) < inner.len else { return ArrayKind.None, inner, ""; }
    let elem = trim_ascii_ws(inner[..lb]);
    let dim = trim_ascii_ws(inner[inc_i64(lb)..dec_i64(inner.len)]);
    return classify_array_suffix(dim), elem, dim;
}

fn lookup_variant_sym(db: const CompilerDb&, file_id: i32, raw: const u8[:]) -> i32, bool {
    let dot = slice_find(raw, ".");
    guard dot > 0 && inc_i64(dot) < raw.len else { return -1, false; }
    let ename = trim_ascii_ws(raw[..dot]);
    let vname = trim_ascii_ws(raw[inc_i64(dot)..]);
    guard ename.len > 0 && vname.len > 0 && slice_find(vname, ".") < 0 else { return -1, false; }
    let sym = find_symbol_in_file(db, file_id, ename);
    guard sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.EnumSym else { return -1, false; }
    if enum_has_variant(db, sym, vname) { return sym, true; }
    return -1, false;
}

// The type an alias names (`type Meters = i64;`, goose_spec.md §3.2), read
// where the alias is declared, when it is a scalar, a struct or an enum.
// Any other type (an array, a slice, an optional, a reference) the emitter
// reads from its text, which a use of the alias does not show: such a use
// is Unsupported.
recursive fn alias_target_desc(db: const CompilerDb&, sym: i32, depth: i32) -> TypeDesc {
    let tsp = db.symbols[sym].type_span;
    let atd = parse_type_desc_depth(db, text_of(db, tsp), tsp.file_id, inc_i32(depth));
    let named = atd.kind == TyKind.Bool || is_int_ty(atd.kind) || is_float_ty(atd.kind)
        || atd.kind == TyKind.Struct || atd.kind == TyKind.Enum;
    guard named && !atd.is_ref && atd.array_kind == ArrayKind.None else { return TypeDesc { kind: TyKind.Unsupported, .. }; }
    return atd;
}

fn parse_array_elem_ty(db: const CompilerDb&, raw: const u8[:], file_id: i32, depth: i32) -> TypeDesc {
    guard depth < 16 else { return TypeDesc { kind: TyKind.Unsupported, .. }; }
    let e = trim_ascii_ws(raw);
    if e.len == 0 { return TypeDesc { kind: TyKind.Unsupported, .. }; }
    var is_c = false;
    var cur = e;
    if slice_starts_with(cur, "const ") {
        is_c = true;
        cur = trim_ascii_ws(cur[6..]);
    }
    let pk = ty_kind_from_prim_name_v2(cur);
    if pk != TyKind.Unknown && pk != TyKind.Void {
        return TypeDesc { kind: pk, is_const: is_c, .. };
    }
    let ak, _, _ = split_array_type_pure(cur);
    if ak != ArrayKind.None {
        var nested = parse_type_desc_depth(db, e, file_id, inc_i32(depth));
        if is_c { nested.is_const = true; }
        return nested;
    }
    if slice_find(cur, "?") >= 0 || slice_find(cur, "<") >= 0 || slice_find(cur, "&") >= 0 {
        return TypeDesc { kind: TyKind.Unsupported, .. };
    }
    let vsym, is_var = lookup_variant_sym(db, file_id, cur);
    if is_var {
        return TypeDesc { kind: TyKind.Variant, sym_id: vsym, is_const: is_c, .. };
    }
    let sym = find_symbol_in_file(db, file_id, cur);
    if sym >= 0 && sym < db.symbols.len {
        let sk = db.symbols[sym].kind;
        if sk == SymKind.StructSym {
            return TypeDesc { kind: TyKind.Struct, sym_id: sym, is_const: is_c, .. };
        }
        if sk == SymKind.EnumSym {
            return TypeDesc { kind: TyKind.Enum, sym_id: sym, is_const: is_c, .. };
        }
        if sk == SymKind.TypeAliasSym {
            var aliased = alias_target_desc(db, sym, depth);
            if is_c { aliased.is_const = true; }
            return aliased;
        }
    }
    return TypeDesc { kind: TyKind.Unsupported, .. };
}

fn build_array_type_desc(
    db:       const CompilerDb&,
    ak:       ArrayKind,
    elem_raw: const u8[:],
    dim_raw:  const u8[:],
    is_const: bool,
    is_ref:   bool,
    file_id:  i32,
    depth:    i32,
) -> TypeDesc {
    let etd = parse_array_elem_ty(db, elem_raw, file_id, inc_i32(depth));
    if etd.kind == TyKind.Unsupported || etd.kind == TyKind.Unknown {
        return TypeDesc { kind: TyKind.Unsupported, .. };
    }
    let is_buf = ak == ArrayKind.Grow || ak == ArrayKind.GrowShrink
        || ak == ArrayKind.Bounded || ak == ArrayKind.StaticCap;
    let s_len = if ak == ArrayKind.Fixed {
        resolve_dim_value(db, dim_raw, file_id)
    } else if ak == ArrayKind.StaticCap && dim_raw.len > 2 {
        resolve_dim_value(db, dim_raw[2..], file_id)
    } else {
        -1
    };
    if etd.kind == TyKind.U8 && !etd.is_const {
        let kind = if is_buf { TyKind.ByteBuf } else { TyKind.ByteSlice };
        return TypeDesc {
            kind:       kind,
            elem_kind:  TyKind.U8,
            is_ref:     is_ref,
            is_const:   is_const,
            is_buf:     is_buf,
            array_kind: ak,
            static_len: s_len,
            elem_const: false,
            ..
        };
    }
    return TypeDesc {
        kind:       TyKind.Slice,
        sym_id:     etd.sym_id,
        elem_kind:  etd.kind,
        is_ref:     is_ref,
        is_const:   is_const,
        is_buf:     is_buf,
        array_kind: ak,
        static_len: s_len,
        elem_const: etd.is_const,
        ..
    };
}

recursive fn parse_type_desc_depth(db: const CompilerDb&, raw: const u8[:], file_id: i32, depth: i32) -> TypeDesc {
    guard depth < 16 else { return TypeDesc { kind: TyKind.Unsupported, .. }; }
    var t = trim_ascii_ws(raw);
    if t.len == 0 || t == "void" { return prim_ty(TyKind.Void); }
    if slice_ends_with(t, "?") && t.len > 1 {
        let inner = parse_type_desc_depth(db, t[..dec_i64(t.len)], file_id, inc_i32(depth));
        if inner.kind == TyKind.Unsupported || inner.kind == TyKind.Unknown {
            return TypeDesc { kind: TyKind.Unsupported, .. };
        }
        return TypeDesc {
            kind:       TyKind.Optional,
            sym_id:     inner.sym_id,
            elem_kind:  inner.kind,
            is_ref:     inner.is_ref,
            is_const:   inner.is_const,
            array_kind: inner.array_kind,
            static_len: inner.static_len,
            ..
        };
    }
    var is_const = false;
    let base_no_ref, is_ref = strip_rel_ref_or_ref(t);
    var body = base_no_ref;
    if slice_starts_with(body, "const ") {
        let inner_body = trim_ascii_ws(body[6..]);
        let ak_peek, _, _ = split_array_type_pure(inner_body);
        if is_ref || ak_peek == ArrayKind.Slice || ak_peek == ArrayKind.None || slice_starts_with(inner_body, "(") {
            is_const = true;
            body = inner_body;
        }
    }
    body = unwrap_outer_parens(body);
    let ak, elem_raw, dim_raw = split_array_type_pure(body);
    if ak != ArrayKind.None {
        return build_array_type_desc(db, ak, elem_raw, dim_raw, is_const, is_ref, file_id, depth);
    }
    if slice_find(body, "<") >= 0 {
        return TypeDesc { kind: TyKind.Unsupported, .. };
    }
    let pk = ty_kind_from_prim_name_v2(body);
    if pk != TyKind.Unknown {
        return TypeDesc { kind: pk, is_ref: is_ref, is_const: is_const, .. };
    }
    let vsym, is_var = lookup_variant_sym(db, file_id, body);
    if is_var {
        return TypeDesc { kind: TyKind.Variant, sym_id: vsym, is_ref: is_ref, is_const: is_const, .. };
    }
    let sym = find_symbol_in_file(db, file_id, body);
    if sym >= 0 && sym < db.symbols.len {
        let sk = db.symbols[sym].kind;
        if sk == SymKind.StructSym {
            return TypeDesc { kind: TyKind.Struct, sym_id: sym, is_ref: is_ref, is_const: is_const, .. };
        }
        if sk == SymKind.EnumSym {
            return TypeDesc { kind: TyKind.Enum, sym_id: sym, is_ref: is_ref, is_const: is_const, .. };
        }
        if sk == SymKind.TypeAliasSym {
            var atd = alias_target_desc(db, sym, depth);
            if atd.kind == TyKind.Unsupported { return atd; }
            if is_ref { atd.is_ref = true; }
            if is_const { atd.is_const = true; }
            return atd;
        }
    }
    return TypeDesc { kind: TyKind.Unsupported, .. };
}

fn parse_type_desc(db: const CompilerDb&, raw: const u8[:], file_id: i32 = -1) -> TypeDesc {
    return parse_type_desc_depth(db, raw, file_id, 0);
}

fn find_struct_field_ex(db: const CompilerDb&, struct_sym: i32, field_name: const u8[:]) -> i32, TypeDesc, bool {
    guard struct_sym >= 0 && struct_sym < db.symbols.len else { return -1, unknown_ty(), false; }
    let s_node = db.symbols[struct_sym].decl_node;
    guard s_node >= 0 && s_node < db.nodes.len else { return -1, unknown_ty(), false; }
    var f = db.nodes[s_node].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl {
            if trim_ascii_ws(text_of(db, db.nodes[f].span)) == field_name {
                let td = parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
                let ro = td.is_const || (db.nodes[f].extra_flags & (PARAM_FLAG_LET_FIELD | PARAM_FLAG_CONST_FIELD)) != 0;
                return f, td, ro;
            }
        }
        f = db.nodes[f].next;
    }
    return -1, unknown_ty(), false;
}

fn find_struct_field(db: const CompilerDb&, struct_sym: i32, field_name: const u8[:]) -> i32, TypeDesc {
    let id, td, _ = find_struct_field_ex(db, struct_sym, field_name);
    return id, td;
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

fn split_top_type_comma(s: const u8[:]) -> const u8[:], const u8[:], bool {
    var depth: i32 = 0;
    for i in s.len {
        let b = s[i];
        if b == '(' || b == '<' || b == '[' { depth = inc_i32(depth); }
        else if (b == ')' || b == '>' || b == ']') && depth > 0 { depth = dec_i32(depth); }
        else if b == ',' && depth == 0 {
            let tail = s[i..];
            return s[..i], tail[1..], true;
        }
    }
    return s, "", false;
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
    for step in inc_i64(raw.len) {
        let part, tail, has_comma = split_top_type_comma(rest);
        let td = parse_type_desc(db, part, ret_span.file_id);
        out_kinds.push(td.kind);
        out_syms.push(td.sym_id);
        out_elems.push(td.elem_kind);
        if !has_comma { break; }
        rest = tail;
    }
}

fn parse_ret_type_list_fn(
    db:        const CompilerDb&,
    fn_node:   i32,
    out_kinds: TyKind[>..]&,
    out_syms:  i32[>..]&,
    out_elems: TyKind[>..]&,
) {
    guard fn_node >= 0 && fn_node < db.nodes.len else {
        out_kinds.clear();
        out_syms.clear();
        out_elems.clear();
        return;
    }
    if db.nodes[fn_node].ret_count > 0 {
        out_kinds.clear();
        out_syms.clear();
        out_elems.clear();
        var cur = db.nodes[fn_node].ret_start;
        for step in db.nodes[fn_node].ret_count {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            let sp = db.nodes[cur].span;
            let td = parse_type_desc(db, text_of(db, sp), sp.file_id);
            out_kinds.push(td.kind);
            out_syms.push(td.sym_id);
            out_elems.push(td.elem_kind);
            cur = db.nodes[cur].next;
        }
        return;
    }
    parse_ret_type_list(db, db.nodes[fn_node].aux_span, out_kinds, out_syms, out_elems);
}

fn pick_fn_overload_sym(db: const CompilerDb&, head_sym: i32, argc: i32) -> i32 {
    var cur = head_sym;
    var first_fn: i32 = -1;
    for step in inc_i32(db.symbols.len as i32) {
        guard cur >= 0 && cur < db.symbols.len else { break; }
        if db.symbols[cur].kind == SymKind.FnSym {
            if first_fn < 0 { first_fn = cur; }
            if argc < 0 || fn_accepts_argc(db, db.symbols[cur].decl_node, argc) {
                return cur;
            }
        }
        let nxt = db.symbols[cur].next_overload;
        guard nxt > cur else { break; }
        cur = nxt;
    }
    return first_fn;
}

fn find_fn_decl_by_name_argc(db: const CompilerDb&, name: const u8[:], argc: i32) -> i32 {
    let head = find_symbol(db, name);
    if head >= 0 {
        let picked = pick_fn_overload_sym(db, head, argc);
        if picked >= 0 && db.symbols[picked].kind == SymKind.FnSym {
            return db.symbols[picked].decl_node;
        }
    }
    var fallback: i32 = -1;
    for i in db.symbols.len {
        if db.symbols[i].kind != SymKind.FnSym { continue; }
        if sym_matches_name(db, i as i32, name) {
            if fallback < 0 { fallback = db.symbols[i].decl_node; }
            if argc < 0 || fn_accepts_argc(db, db.symbols[i].decl_node, argc) {
                return db.symbols[i].decl_node;
            }
        }
    }
    return fallback;
}

fn find_fn_decl_by_name(db: const CompilerDb&, name: const u8[:]) -> i32 {
    return find_fn_decl_by_name_argc(db, name, -1);
}

fn find_fn_decl_in_file_argc(db: const CompilerDb&, file_id: i32, name: const u8[:], argc: i32) -> i32 {
    if slice_starts_with(name, "::") && name.len > 2 {
        let gsym = find_symbol_global(db, name[2..]);
        let picked = pick_fn_overload_sym(db, gsym, argc);
        return if picked >= 0 { db.symbols[picked].decl_node } else { -1 };
    }
    var resolved: u8[>..] = [];
    if resolve_ns_alias_dyn(db, file_id, name, resolved) {
        let sym = find_symbol(db, resolved[..]);
        let picked = pick_fn_overload_sym(db, sym, argc);
        return if picked >= 0 { db.symbols[picked].decl_node } else { -1 };
    }
    return find_fn_decl_by_name_argc(db, name, argc);
}

fn find_fn_decl_in_file(db: const CompilerDb&, file_id: i32, name: const u8[:]) -> i32 {
    return find_fn_decl_in_file_argc(db, file_id, name, -1);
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

fn push_local(
    ctx:            TypeCtx&,
    name:           Span,
    ty:             TypeDesc,
    is_var:         bool,
    is_slice_alias: bool = false,
    alias_root:     i32  = -1,
) {
    ctx.locals.push(ScopeEntry {
        name:           name,
        ty:             ty,
        depth:          ctx.cur_depth,
        is_var:         is_var,
        is_slice_alias: is_slice_alias,
        alias_root:     alias_root,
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
    if cur == target { return; }
    if target == TyKind.F32 && cur == TyKind.F64 && float_from_literals(db, node_id) {
        retype_float_literals(db, node_id, TyKind.F32);
        return;
    }
    if is_float_ty(target) && (cur == TyKind.F32 || cur == TyKind.IntLit || is_int_ty(cur)) {
        if cur == TyKind.IntLit { db.nodes[node_id].ty_kind = target; }
        else { db.nodes[node_id].coerce_ty = target; }
        return;
    }
    if !is_int_ty(target) { return; }
    if cur == TyKind.IntLit {
        db.nodes[node_id].ty_kind = target;
        return;
    }
    if is_int_ty(cur) && can_implicitly_widen(cur, target) {
        db.nodes[node_id].coerce_ty = target;
    }
}

fn is_untyped_float_global(db: const CompilerDb&, node_id: i32) -> bool {
    var sid = db.nodes[node_id].ref_sym;
    if sid < 0 {
        sid = find_symbol_in_file(db, db.nodes[node_id].span.file_id, trim_ascii_ws(text_of(db, db.nodes[node_id].span)));
    }
    guard sid >= 0 && sid < db.symbols.len && db.symbols[sid].kind == SymKind.ConstSym && db.symbols[sid].is_const_global else { return false; }
    guard trim_ascii_ws(text_of(db, db.symbols[sid].type_span)).len == 0 else { return false; }
    let decl = db.symbols[sid].decl_node;
    let rhs = if decl >= 0 && decl < db.nodes.len { db.nodes[decl].first } else { -1 };
    return rhs >= 0 && rhs < db.nodes.len && (db.nodes[rhs].kind == AstKind.FloatLit || is_float_ty(db.nodes[rhs].ty_kind));
}

fn float_operand_from_literals(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    return is_int_or_lit(db.nodes[node_id].ty_kind) || float_from_literals(db, node_id);
}

// A float whose float-ness comes only from float literals (goose_spec.md
// §6.3): a float literal, an arithmetic operator, unary minus or `if` over
// such floats and integers (`n * 0.5`), or a global without a written type
// holding one. It is an f64 where nothing gives it a type, and adapts to an
// f32 destination or operand, computed in 32 bits throughout.
recursive fn float_from_literals(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.FloatLit { return true; }
    guard db.nodes[node_id].ty_kind == TyKind.F64 else { return false; }
    let a = db.nodes[node_id].first;
    if k == AstKind.IntLit || k == AstKind.CharLit { return true; }
    if k == AstKind.Ident { return is_untyped_float_global(db, node_id); }
    if k == AstKind.UnaryExpr { return db.nodes[node_id].op_tok == TOK_MINUS && float_operand_from_literals(db, a); }
    if k == AstKind.IfExpr {
        let t = next_of(db, a);
        return float_operand_from_literals(db, t) && float_operand_from_literals(db, next_of(db, t));
    }
    guard k == AstKind.BinaryExpr else { return false; }
    let op = db.nodes[node_id].op_tok;
    let arith = op == TOK_PLUS || op == TOK_MINUS || op == TOK_MUL || op == TOK_DIV || op == TOK_MOD;
    return arith && float_operand_from_literals(db, a) && float_operand_from_literals(db, next_of(db, a));
}

// Gives a float from literals (float_from_literals) the f32 type it adapts
// to: its operators compute at f32, and an integer operand converts to f32,
// as a float global does, its f64 rounded once (goose_spec.md §6.3).
recursive fn retype_float_literals(db: CompilerDb&, node_id: i32, target: TyKind) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    if is_int_ty(db.nodes[node_id].ty_kind) || k == AstKind.Ident {
        db.nodes[node_id].coerce_ty = target;
        return;
    }
    db.nodes[node_id].ty_kind = target;
    let a = db.nodes[node_id].first;
    if k == AstKind.UnaryExpr {
        retype_float_literals(db, a, target);
    } else if k == AstKind.BinaryExpr {
        retype_float_literals(db, a, target);
        retype_float_literals(db, next_of(db, a), target);
    } else if k == AstKind.IfExpr {
        retype_float_literals(db, next_of(db, a), target);
        retype_float_literals(db, next_of(db, next_of(db, a)), target);
    }
}

// An operand that is a float from literals beside an f32 one adapts to it
// (goose_spec.md §6.1): `x * 0.5` with `x: f32` is an f32 multiply.
fn adapt_to_f32(db: CompilerDb&, node_id: i32, own: TyKind, other: TyKind) -> bool {
    guard own == TyKind.F64 && other == TyKind.F32 && float_from_literals(db, node_id) else { return false; }
    retype_float_literals(db, node_id, TyKind.F32);
    return true;
}

// A value of type `src` at a destination of type `dest`: an integer constant
// takes the destination's integer type, an integer widens to it, and an
// integer or an f32 converts to a float destination (goose_spec.md §3.1,
// §6.3).
fn mark_dest_coercion(db: CompilerDb&, node_id: i32, dest: TyKind, src: TyKind) {
    if (is_int_ty(dest) && is_int_or_lit(src)) || (is_float_ty(dest) && (is_int_or_lit(src) || is_float_ty(src))) {
        mark_coercion(db, node_id, dest);
    }
}

// An index, a slice bound or a count, which Goose takes of any integer type
// (goose_spec.md §3.10, §10.4) and Hiss.get and the like as an Int64. A u64
// above i64.max is cast to a negative Int64, out of bounds as the u64 is.
fn mark_index_coercion(db: CompilerDb&, node_id: i32) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let cur = db.nodes[node_id].ty_kind;
    if cur == TyKind.IntLit {
        db.nodes[node_id].ty_kind = TyKind.I64;
    } else if is_int_ty(cur) && cur != TyKind.I64 {
        db.nodes[node_id].coerce_ty = TyKind.I64;
    }
}

fn unify_num_ty(a: TyKind, b: TyKind) -> TyKind {
    if a == TyKind.F64 || b == TyKind.F64 {
        if is_float_ty(a) || is_int_or_lit(a) {
            if is_float_ty(b) || is_int_or_lit(b) { return TyKind.F64; }
        }
        return TyKind.Unknown;
    }
    if a == TyKind.F32 || b == TyKind.F32 {
        if is_float_ty(a) || is_int_or_lit(a) {
            if is_float_ty(b) || is_int_or_lit(b) { return TyKind.F32; }
        }
        return TyKind.Unknown;
    }
    return unify_bin_int(a, b);
}

fn record_node_ty(db: CompilerDb&, node_id: i32, td: TypeDesc) -> TypeDesc {
    guard node_id >= 0 && node_id < db.nodes.len else { return td; }
    db.nodes[node_id].ty_kind = td.kind;
    db.nodes[node_id].ty_sym = td.sym_id;
    db.nodes[node_id].elem_ty = td.elem_kind;
    db.nodes[node_id].array_kind = td.array_kind;
    db.nodes[node_id].arr_len = td.static_len;
    if td.is_buf {
        db.nodes[node_id].flags = db.nodes[node_id].flags | IDENT_FLAG_BUF;
    }
    return td;
}

fn infer_string_lit_ty(db: CompilerDb&, node_id: i32) -> TypeDesc {
    let raw = text_of(db, db.nodes[node_id].span);
    let inner_len = if raw.len >= 2 && (raw[0] == '"' || raw[0] == '\'') {
        sub_i64(raw.len, 2)
    } else {
        raw.len
    };
    let td = TypeDesc {
        kind:       TyKind.ByteSlice,
        elem_kind:  TyKind.U8,
        is_const:   true,
        array_kind: ArrayKind.Slice,
        static_len: if inner_len <= 2147483647 { inner_len as i32 } else { -1 },
        ..
    };
    return record_node_ty(db, node_id, td);
}

fn infer_default_call_ty(db: CompilerDb&, ctx: const TypeCtx&, node_id: i32) -> TypeDesc {
    let fid = db.nodes[node_id].span.file_id;
    if db.nodes[node_id].gen_count == 1 {
        let ga = db.nodes[node_id].gen_start;
        if ga >= 0 && ga < db.nodes.len {
            let ty_txt = text_of(db, db.nodes[ga].span);
            if trim_ascii_ws(ty_txt).len > 0 {
                return record_node_ty(db, node_id, parse_type_desc(db, ty_txt, fid));
            }
        }
    }
    let aux_txt = text_of(db, db.nodes[node_id].aux_span);
    if trim_ascii_ws(aux_txt).len > 0 && slice_find(aux_txt, "default<") < 0 {
        return record_node_ty(db, node_id, parse_type_desc(db, aux_txt, fid));
    }
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    if slice_starts_with(name, "default<") && slice_ends_with(name, ">()") && name.len > 11 {
        return record_node_ty(db, node_id, parse_type_desc(db, name[8..sub_i64(name.len, 3)], fid));
    }
    return record_node_ty(db, node_id, unknown_ty());
}

// The type infer_expr recorded on a node, as far as the node keeps it, for
// a value that is not written to (a global's initializer).
fn recorded_const_ty(db: const CompilerDb&, node_id: i32) -> TypeDesc {
    return TypeDesc {
        kind:       db.nodes[node_id].ty_kind,
        sym_id:     db.nodes[node_id].ty_sym,
        elem_kind:  db.nodes[node_id].elem_ty,
        is_const:   true,
        array_kind: db.nodes[node_id].array_kind,
        static_len: db.nodes[node_id].arr_len,
        elem_const: db.nodes[node_id].elem_ty == TyKind.ByteSlice,
        ..
    };
}

// A global without a written type is what its initializer is, as
// type_check_all_functions recorded it before any function's: an integer
// constant expression (IntLit) is a named constant, which each use adapts
// (goose_spec.md §3.1); a float one an f64 that adapts as a float literal
// does (§6.3); anything else the type of its value (a string, a bool, a
// cast's type, a struct, an enum, an array literal's, §4.2). Unknown where
// the sema does not infer it, never assumed an integer.
fn untyped_global_ty(db: const CompilerDb&, sym: i32) -> TypeDesc {
    let decl = db.symbols[sym].decl_node;
    let rhs = if decl >= 0 && decl < db.nodes.len { db.nodes[decl].first } else { -1 };
    guard rhs >= 0 && rhs < db.nodes.len else { return unknown_ty(); }
    if db.nodes[rhs].kind == AstKind.FloatLit || is_float_ty(db.nodes[rhs].ty_kind) { return prim_ty(TyKind.F64); }
    return recorded_const_ty(db, rhs);
}

// A `let` or `const` global's type: the written one, else its initializer's
// (untyped_global_ty).
fn const_value_desc(db: const CompilerDb&, sym: i32) -> TypeDesc {
    let tsp = db.symbols[sym].type_span;
    guard trim_ascii_ws(text_of(db, tsp)).len == 0 else { return parse_type_desc(db, text_of(db, tsp), tsp.file_id); }
    return untyped_global_ty(db, sym);
}

fn infer_ident_ty(db: CompilerDb&, ctx: const TypeCtx&, node_id: i32) -> TypeDesc {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let fid = db.nodes[node_id].span.file_id;
    if name.len >= 2 && name[0] == '"' {
        return infer_string_lit_ty(db, node_id);
    }
    if slice_starts_with(name, "default<") && slice_ends_with(name, ">()") {
        return infer_default_call_ty(db, ctx, node_id);
    }
    let lidx = find_local(db, ctx, name);
    if lidx >= 0 {
        return record_node_ty(db, node_id, ctx.locals[lidx].ty);
    }
    let sym = find_symbol_in_file(db, fid, name);
    if sym >= 0 && sym < db.symbols.len {
        let sk = db.symbols[sym].kind;
        if sk == SymKind.ConstSym {
            let td = parse_type_desc(db, text_of(db, db.symbols[sym].type_span), db.symbols[sym].type_span.file_id);
            let res = if td.kind == TyKind.Void { untyped_global_ty(db, sym) } else { td };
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
    if op == TOK_GT || op == TOK_GE { return true; }
    return op == TOK_REF_EQ || op == TOK_REF_NE;
}

fn is_known_nonneg_node(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.IntLit || k == AstKind.CharLit { return true; }
    if k == AstKind.FieldExpr {
        let fnm = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
        return fnm == "len" || fnm == "cap";
    }
    return false;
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
    if adapt_to_f32(db, lhs, lt.kind, rt.kind) || adapt_to_f32(db, rhs, rt.kind, lt.kind) {
        return record_node_ty(db, node_id, prim_ty(if is_cmp_tok(op) { TyKind.Bool } else { TyKind.F32 }));
    }
    if is_cmp_tok(op) {
        if (lt.kind == TyKind.U64 && is_signed_ty(rt.kind) && is_known_nonneg_node(db, rhs))
            || (rt.kind == TyKind.U64 && is_signed_ty(lt.kind) && is_known_nonneg_node(db, lhs)) {
            mark_coercion(db, lhs, TyKind.U64);
            mark_coercion(db, rhs, TyKind.U64);
            return record_node_ty(db, node_id, prim_ty(TyKind.Bool));
        }
        let uni = unify_num_ty(lt.kind, rt.kind);
        if is_int_ty(uni) || is_float_ty(uni) {
            mark_coercion(db, lhs, uni);
            mark_coercion(db, rhs, uni);
        }
        return record_node_ty(db, node_id, prim_ty(TyKind.Bool));
    }
    let uni = unify_num_ty(lt.kind, rt.kind);
    if is_int_ty(uni) || is_float_ty(uni) {
        mark_coercion(db, lhs, uni);
        mark_coercion(db, rhs, uni);
        return record_node_ty(db, node_id, prim_ty(uni));
    }
    if uni == TyKind.IntLit && is_int_ty(expected.kind) {
        mark_coercion(db, lhs, expected.kind);
        mark_coercion(db, rhs, expected.kind);
        return record_node_ty(db, node_id, prim_ty(expected.kind));
    }
    if is_int_ty(lt.kind) && is_int_ty(rt.kind) && uni == TyKind.Unknown {
        return record_node_ty(db, node_id, prim_ty(TyKind.Unsupported));
    }
    return record_node_ty(db, node_id, prim_ty(uni));
}

// How a function's parameters take a call's arguments, by the arguments'
// types: 2 exactly, 1 by an implicit conversion or a literal, 0 not at all.
// The plan resolution (find_plan_by_node) and the typing of a call's
// arguments (pick_call_overload) choose among same-arity overloads by it.
fn plan_param_sig_score(db: const CompilerDb&, fn_node: i32, call_node: i32) -> i32 {
    var p = db.nodes[fn_node].first;
    var a = db.nodes[call_node].first;
    var score: i32 = 2;
    for step in db.nodes.len {
        let has_p = p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.ParamDecl;
        let has_a = a >= 0 && a < db.nodes.len;
        if !has_p && !has_a { return score; }
        // A parameter the call leaves to its default (goose_spec.md §7.1).
        if has_p && !has_a { return if (db.nodes[p].extra_flags & PARAM_FLAG_HAS_DEFAULT) != 0 { score } else { 0 }; }
        if has_p != has_a { return 0; }
        let ptd = parse_type_desc(db, text_of(db, db.nodes[p].aux_span), db.nodes[p].aux_span.file_id);
        let aty = db.nodes[a].ty_kind;
        // Which struct or enum, where both sides know it: overloads on
        // `const Tea&` and `const Xtea&` differ only there.
        let asym = db.nodes[a].ty_sym;
        if (aty == TyKind.Struct || aty == TyKind.Enum || aty == TyKind.Variant) && ptd.kind == aty && asym >= 0 && ptd.sym_id >= 0 && asym != ptd.sym_id {
            return 0;
        }
        let aak = db.nodes[a].array_kind;
        if aak != ArrayKind.None && ptd.array_kind != ArrayKind.None {
            if ptd.array_kind != aak {
                if ptd.array_kind == ArrayKind.Slice { score = 1; }
                else { return 0; }
            } else if ptd.array_kind == ArrayKind.Fixed && ptd.static_len >= 0 && db.nodes[a].arr_len >= 0 && ptd.static_len != db.nodes[a].arr_len {
                return 0;
            }
        }
        if db.nodes[a].kind == AstKind.IntLit || aty == TyKind.Unknown || aty == TyKind.IntLit {
            score = 1;
        } else if ptd.kind != aty {
            if (is_int_ty(ptd.kind) && can_implicitly_widen(aty, ptd.kind)) || (is_float_ty(ptd.kind) && (is_int_ty(aty) || aty == TyKind.F32)) {
                score = 1;
            } else {
                return 0;
            }
        }
        p = db.nodes[p].next;
        a = db.nodes[a].next;
    }
    return score;
}

// The head of the overload chain a call's name resolves to, as
// find_fn_decl_in_file_argc resolves it, or -1.
fn call_overload_head(db: const CompilerDb&, file_id: i32, name: const u8[:]) -> i32 {
    if slice_starts_with(name, "::") && name.len > 2 { return find_symbol_global(db, name[2..]); }
    var resolved: u8[>..] = [];
    if resolve_ns_alias_dyn(db, file_id, name, resolved) { return find_symbol(db, resolved[..]); }
    return find_symbol(db, name);
}

// The function a call's arguments are typed against. `first` takes them
// (find_fn_decl_in_file_argc); where other overloads of that arity differ
// by their parameters' types, the arguments' own types pick one as the plan
// resolution picks it (plan_param_sig_score): the exact match, else the one
// match by implicit conversion, else `first`. Typed against the first, an
// f32 argument of `fract(x: f64)`/`fract(x: f32)` was converted to f64.
recursive fn pick_call_overload(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, first: i32, argc: i32) -> i32 {
    guard first >= 0 else { return first; }
    var cands: i32[..16] = [];
    var cur = call_overload_head(db, db.nodes[node_id].span.file_id, trim_ascii_ws(text_of(db, db.nodes[node_id].span)));
    for step in db.symbols.len {
        guard cur >= 0 && cur < db.symbols.len else { break; }
        let d = db.symbols[cur].decl_node;
        if db.symbols[cur].kind == SymKind.FnSym && fn_accepts_argc(db, d, argc) && cands.len < cands.cap {
            cands.push(d);
        }
        let nxt = db.symbols[cur].next_overload;
        guard nxt > cur else { break; }
        cur = nxt;
    }
    guard cands.len >= 2 else { return first; }
    var a = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard a >= 0 && a < db.nodes.len else { break; }
        infer_expr(db, ctx, a, unknown_ty());
        a = db.nodes[a].next;
    }
    var exact:   i32 = -1;
    var exact_n: i32 = 0;
    var widen:   i32 = -1;
    var widen_n: i32 = 0;
    for ci in cands.len {
        let sc = plan_param_sig_score(db, cands[ci], node_id);
        if sc == 2 {
            exact = cands[ci];
            exact_n = inc_i32(exact_n);
        } else if sc == 1 {
            widen = cands[ci];
            widen_n = inc_i32(widen_n);
        }
    }
    if exact_n == 1 { return exact; }
    return if exact_n == 0 && widen_n == 1 { widen } else { first };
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
        if (is_int_ty(p_ty.kind) && is_int_or_lit(at.kind)) || (is_float_ty(p_ty.kind) && (is_int_or_lit(at.kind) || is_float_ty(at.kind))) {
            mark_coercion(db, arg_n, p_ty.kind);
        }
        if p_ty.is_ref && !p_ty.is_const && db.nodes[arg_n].kind == AstKind.Ident {
            let lidx = find_local(db, ctx, trim_ascii_ws(text_of(db, db.nodes[arg_n].span)));
            if lidx < 0 || (!ctx.locals[lidx].is_var && !ctx.locals[lidx].ty.is_ref) {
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
    let uni = unify_num_ty(lt.kind, rt.kind);
    if is_int_ty(uni) || is_float_ty(uni) {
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

fn infer_clamp_call(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, expected: TypeDesc) -> TypeDesc {
    let a0 = db.nodes[node_id].first;
    let a1 = if a0 >= 0 { db.nodes[a0].next } else { -1 };
    let a2 = if a1 >= 0 { db.nodes[a1].next } else { -1 };
    let t0 = infer_expr(db, ctx, a0, expected);
    let t1 = infer_expr(db, ctx, a1, expected);
    let t2 = infer_expr(db, ctx, a2, expected);
    let u01 = unify_num_ty(t0.kind, t1.kind);
    let uni = unify_num_ty(u01, t2.kind);
    let tgt = if uni == TyKind.IntLit && is_int_ty(expected.kind) { expected.kind } else { uni };
    if is_int_ty(tgt) || is_float_ty(tgt) {
        mark_coercion(db, a0, tgt);
        mark_coercion(db, a1, tgt);
        mark_coercion(db, a2, tgt);
    }
    return record_node_ty(db, node_id, prim_ty(tgt));
}

fn infer_bit_builtin_call(db: CompilerDb&, ctx: TypeCtx&, node_id: i32) -> TypeDesc {
    let a0 = db.nodes[node_id].first;
    let at = infer_expr(db, ctx, a0, prim_ty(TyKind.U64));
    if (is_int_ty(at.kind) && !is_signed_ty(at.kind)) || at.kind == TyKind.IntLit {
        mark_coercion(db, a0, TyKind.U64);
    }
    return record_node_ty(db, node_id, prim_ty(TyKind.I64));
}

fn infer_buf_ufcs_call(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, name: const u8[:]) -> TypeDesc, bool {
    let recv = db.nodes[node_id].first;
    let arg0 = if recv >= 0 { db.nodes[recv].next } else { -1 };
    let arg1 = if arg0 >= 0 { db.nodes[arg0].next } else { -1 };
    let rt = infer_expr(db, ctx, recv, unknown_ty());
    guard rt.kind == TyKind.ByteBuf || (rt.kind == TyKind.Slice && rt.is_buf) || (name == "move_from" && is_slice_or_buf_ty(rt.kind)) else {
        return unknown_ty(), false;
    }
    let elem_td = TypeDesc { kind: rt.elem_kind, sym_id: rt.sym_id, .. };
    if name == "push" {
        let at = infer_expr(db, ctx, arg0, elem_td);
        mark_dest_coercion(db, arg0, rt.elem_kind, at.kind);
        let p = db.nodes[node_id].parent;
        let is_stmt = p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.Block;
        let ret = if is_stmt { prim_ty(TyKind.Void) } else { TypeDesc { kind: rt.elem_kind, sym_id: rt.sym_id, is_ref: true, .. } };
        return record_node_ty(db, node_id, ret), true;
    }
    if name == "append" || name == "move_from" {
        // A run of the receiver's elements, which an array literal adapts to.
        let run_kind = if rt.kind == TyKind.Slice { TyKind.Slice } else { TyKind.ByteSlice };
        infer_expr(db, ctx, arg0, TypeDesc { kind: run_kind, sym_id: rt.sym_id, elem_kind: rt.elem_kind, .. });
        return record_node_ty(db, node_id, prim_ty(TyKind.Void)), true;
    }
    if name == "pop" {
        return record_node_ty(db, node_id, elem_td), true;
    }
    if name == "pop_n" {
        infer_expr(db, ctx, arg0, prim_ty(TyKind.I64));
        mark_index_coercion(db, arg0);
        return record_node_ty(db, node_id, prim_ty(TyKind.Void)), true;
    }
    if name == "resize" {
        infer_expr(db, ctx, arg0, prim_ty(TyKind.I64));
        mark_index_coercion(db, arg0);
        if arg1 >= 0 {
            let vt = infer_expr(db, ctx, arg1, elem_td);
            mark_dest_coercion(db, arg1, rt.elem_kind, vt.kind);
        }
        return record_node_ty(db, node_id, prim_ty(TyKind.Void)), true;
    }
    return record_node_ty(db, node_id, prim_ty(TyKind.Void)), true;
}

fn is_buf_ufcs_name(name: const u8[:]) -> bool {
    if name == "push" || name == "append" || name == "pop" || name == "pop_n" { return true; }
    return name == "clear" || name == "resize" || name == "move_from";
}

fn infer_extra_builtin(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, name: const u8[:], argc: i32, expected: TypeDesc) -> TypeDesc, bool {
    let base = strip_ns_prefix(name);
    if base == "default" && argc == 0 {
        return infer_default_call_ty(db, ctx, node_id), true;
    }
    if (base == "abort" || base == "panic" || base == "exit") && argc <= 1 {
        if db.nodes[node_id].first >= 0 { infer_expr(db, ctx, db.nodes[node_id].first, unknown_ty()); }
        return record_node_ty(db, node_id, prim_ty(TyKind.Void)), true;
    }
    if (base == "copy" || base == "abs") && argc == 1 {
        let at = infer_expr(db, ctx, db.nodes[node_id].first, expected);
        return record_node_ty(db, node_id, at), true;
    }
    if base == "clamp" && argc == 3 {
        return infer_clamp_call(db, ctx, node_id, expected), true;
    }
    if (base == "div_euclid" || base == "rem") && argc == 2 {
        return infer_minmax_call(db, ctx, node_id, expected), true;
    }
    if base == "print" || base == "format" {
        var cur = db.nodes[node_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            infer_expr(db, ctx, cur, unknown_ty());
            cur = db.nodes[cur].next;
        }
        return record_node_ty(db, node_id, prim_ty(TyKind.Void)), true;
    }
    if base == "str" {
        var cur = db.nodes[node_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            infer_expr(db, ctx, cur, unknown_ty());
            cur = db.nodes[cur].next;
        }
        return record_node_ty(db, node_id, TypeDesc { kind: TyKind.ByteBuf, elem_kind: TyKind.U8, is_buf: true, array_kind: ArrayKind.Grow, .. }), true;
    }
    return unknown_ty(), false;
}

fn infer_call_expr(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, expected: TypeDesc) -> TypeDesc {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    if name == "assert" && db.nodes[node_id].kind == AstKind.CallExpr {
        infer_expr(db, ctx, db.nodes[node_id].first, prim_ty(TyKind.Bool));
        return record_node_ty(db, node_id, prim_ty(TyKind.Void));
    }
    if db.nodes[node_id].kind == AstKind.UfcsCallExpr && is_buf_ufcs_name(name) {
        let btd, handled = infer_buf_ufcs_call(db, ctx, node_id, name);
        if handled { return btd; }
    }
    let argc = count_call_args(db, node_id);
    let fn_node = pick_call_overload(db, ctx, node_id, find_fn_decl_in_file_argc(db, db.nodes[node_id].span.file_id, name, argc), argc);
    if fn_node < 0 && db.nodes[node_id].kind == AstKind.CallExpr {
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
            infer_expr(db, ctx, a1, prim_ty(TyKind.I64));
            mark_index_coercion(db, a1);
            return record_node_ty(db, node_id, prim_ty(TyKind.U64));
        }
        let etd, eok = infer_extra_builtin(db, ctx, node_id, name, argc, expected);
        if eok { return etd; }
    }
    infer_call_args(db, ctx, node_id, fn_node);
    if fn_node < 0 {
        return record_node_ty(db, node_id, unknown_ty());
    }
    var rks:     TyKind[>..] = [];
    var rsyms:   i32[>..]    = [];
    var r_elems: TyKind[>..] = [];
    parse_ret_type_list_fn(db, fn_node, rks, rsyms, r_elems);
    if rks.len == 0 {
        return record_node_ty(db, node_id, prim_ty(TyKind.Void));
    }
    var r0 = TypeDesc { kind: rks[0], sym_id: rsyms[0], elem_kind: r_elems[0], .. };
    if db.nodes[fn_node].ret_count > 0 {
        let rt0 = db.nodes[fn_node].ret_start;
        if rt0 >= 0 && rt0 < db.nodes.len {
            r0 = parse_type_desc(db, text_of(db, db.nodes[rt0].span), db.nodes[rt0].span.file_id);
        }
    } else {
        let raw_ret = trim_ascii_ws(text_of(db, db.nodes[fn_node].aux_span));
        let p0, _, _ = split_top_type_comma(raw_ret);
        if p0.len > 0 && p0 != "void" {
            r0 = parse_type_desc(db, p0, db.nodes[fn_node].aux_span.file_id);
        }
    }
    return record_node_ty(db, node_id, r0);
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
    if is_slice_or_buf_ty(bt.kind) && (fname == "len" || fname == "cap") {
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
    // A variant literal's fields are typed as a struct literal's; the
    // literal itself stays untyped, as hiss has no variant types.
    let is_variant = sym >= 0 && db.symbols[sym].kind == SymKind.VariantSym;
    guard sym >= 0 && (db.symbols[sym].kind == SymKind.StructSym || is_variant) else {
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
            if (is_int_ty(ftd.kind) && is_int_or_lit(vt.kind)) || (is_float_ty(ftd.kind) && (is_int_or_lit(vt.kind) || is_float_ty(vt.kind))) {
                mark_coercion(db, val_n, ftd.kind);
            }
        }
        child = db.nodes[child].next;
    }
    if is_variant { return record_node_ty(db, node_id, unknown_ty()); }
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
    let uni = unify_num_ty(tt.kind, et.kind);
    if is_int_ty(uni) || is_float_ty(uni) {
        mark_coercion(db, then_n, uni);
        mark_coercion(db, else_n, uni);
        return record_node_ty(db, node_id, prim_ty(uni));
    }
    if uni == TyKind.IntLit && is_int_ty(expected.kind) {
        mark_coercion(db, then_n, expected.kind);
        mark_coercion(db, else_n, expected.kind);
        return record_node_ty(db, node_id, prim_ty(expected.kind));
    }
    if tt.kind != TyKind.Unknown {
        return record_node_ty(db, node_id, tt);
    }
    return record_node_ty(db, node_id, et);
}

fn infer_slice_expr(db: CompilerDb&, ctx: TypeCtx&, node_id: i32) -> TypeDesc {
    let base = db.nodes[node_id].first;
    let bt = infer_expr(db, ctx, base, unknown_ty());
    var cur = if base >= 0 { db.nodes[base].next } else { -1 };
    for step in 2 {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        infer_expr(db, ctx, cur, prim_ty(TyKind.I64));
        mark_index_coercion(db, cur);
        cur = db.nodes[cur].next;
    }
    if is_slice_or_buf_ty(bt.kind) {
        if bt.kind == TyKind.Slice {
            return record_node_ty(db, node_id, TypeDesc {
                kind:       TyKind.Slice,
                sym_id:     bt.sym_id,
                elem_kind:  bt.elem_kind,
                is_const:   bt.is_const,
                array_kind: ArrayKind.Slice,
                elem_const: bt.elem_const,
                ..
            });
        }
        return record_node_ty(db, node_id, TypeDesc {
            kind:       TyKind.ByteSlice,
            elem_kind:  TyKind.U8,
            is_const:   bt.is_const,
            array_kind: ArrayKind.Slice,
            ..
        });
    }
    return record_node_ty(db, node_id, unknown_ty());
}

recursive fn bind_pat_node(db: CompilerDb&, ctx: TypeCtx&, pat_n: i32, scrut_ty: TypeDesc) {
    guard pat_n >= 0 && pat_n < db.nodes.len else { return; }
    let pk = db.nodes[pat_n].kind;
    if pk == AstKind.PatOr {
        var child = db.nodes[pat_n].first;
        for step in db.nodes.len {
            guard child >= 0 && child < db.nodes.len else { break; }
            bind_pat_node(db, ctx, child, scrut_ty);
            child = db.nodes[child].next;
        }
        return;
    }
    if pk == AstKind.PatVariant && db.nodes[pat_n].first >= 0 {
        let binder = db.nodes[pat_n].first;
        let is_ref = (db.nodes[pat_n].extra_flags & PAT_FLAG_REF_BIND) != 0;
        let vtd = TypeDesc {
            kind:     TyKind.Variant,
            sym_id:   scrut_ty.sym_id,
            is_ref:   is_ref,
            is_const: scrut_ty.is_const,
            ..
        };
        push_local(ctx, db.nodes[binder].span, vtd, false);
    }
}

recursive fn infer_match_expr(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, expected: TypeDesc) -> TypeDesc {
    let scrut = db.nodes[node_id].first;
    let st = infer_expr(db, ctx, scrut, unknown_ty());
    var arm = if scrut >= 0 { db.nodes[scrut].next } else { -1 };
    var res = unknown_ty();
    for step in db.nodes.len {
        guard arm >= 0 && arm < db.nodes.len else { break; }
        let saved = ctx.cur_depth;
        ctx.cur_depth = inc_i32(ctx.cur_depth);
        if db.nodes[arm].extra_count > 0 {
            bind_pat_node(db, ctx, db.nodes[arm].extra_start, st);
        }
        let body = db.nodes[arm].first;
        if body >= 0 && db.nodes[body].kind != AstKind.Block {
            let at = infer_expr(db, ctx, body, expected);
            if res.kind == TyKind.Unknown {
                res = at;
            } else if is_int_or_lit(res.kind) && is_int_or_lit(at.kind) {
                let uni = unify_num_ty(res.kind, at.kind);
                if uni != TyKind.Unknown { res = prim_ty(uni); }
            } else if is_float_ty(res.kind) || is_float_ty(at.kind) {
                let uni = unify_num_ty(res.kind, at.kind);
                if uni != TyKind.Unknown { res = prim_ty(uni); }
            }
        } else if body >= 0 {
            type_block(db, ctx, body);
        }
        pop_scope(ctx, saved);
        ctx.cur_depth = saved;
        arm = db.nodes[arm].next;
    }
    let target = if is_int_ty(expected.kind) && is_int_or_lit(res.kind) {
        expected.kind
    } else if is_float_ty(expected.kind) && (is_float_ty(res.kind) || is_int_or_lit(res.kind)) {
        expected.kind
    } else if is_int_ty(res.kind) || is_float_ty(res.kind) {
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

// Two element types of one array literal: numbers unify (§6.1), anything
// else must be the same type.
fn join_elem_ty(a: TypeDesc, b: TypeDesc) -> TypeDesc {
    let an = is_int_or_lit(a.kind) || is_float_ty(a.kind);
    let bn = is_int_or_lit(b.kind) || is_float_ty(b.kind);
    if an && bn { return prim_ty(unify_num_ty(a.kind, b.kind)); }
    if a.kind == b.kind && a.sym_id == b.sym_id && a.kind != TyKind.Slice { return a; }
    return unknown_ty();
}

fn is_array_lit_elem_kind(k: TyKind) -> bool {
    if is_int_ty(k) || is_float_ty(k) || k == TyKind.Bool || k == TyKind.ByteSlice { return true; }
    return k == TyKind.Struct || k == TyKind.Enum;
}

fn array_lit_count(db: const CompilerDb&, node_id: i32, repeat: bool, elems: i32) -> i32 {
    guard repeat else { return elems; }
    let first = db.nodes[node_id].first;
    let cnt = if first >= 0 { db.nodes[first].next } else { -1 };
    guard cnt >= 0 && db.nodes[cnt].kind == AstKind.IntLit else { return -1; }
    let v, ok = eval_int_literal_str(text_of(db, db.nodes[cnt].span));
    return if ok && v <= 2147483647 { v as i32 } else { -1 };
}

// An array literal no destination types is a `T[k]` of its elements'
// common type (goose_spec.md §4.2), an untyped integer constant being an
// i64, or a u64 above i64.max (§3.1): `for a in [3, 5, 8, 9]` walks i64s,
// `let NAMES = ["from", "to"];` is an array of strings.
fn infer_array_lit_own(db: CompilerDb&, ctx: TypeCtx&, node_id: i32) -> TypeDesc {
    let repeat = (db.nodes[node_id].flags & ARRAY_LIT_FLAG_REPEAT) != 0;
    var elem = unknown_ty();
    var n: i32 = 0;
    var any_u64 = false;
    var cur = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let et = infer_expr(db, ctx, cur, unknown_ty());
        if et.kind == TyKind.IntLit && int_const_is_u64(db, cur) { any_u64 = true; }
        elem = if n == 0 { et } else { join_elem_ty(elem, et) };
        n = inc_i32(n);
        cur = db.nodes[cur].next;
        if repeat {
            infer_expr(db, ctx, cur, unknown_ty());
            break;
        }
    }
    if elem.kind == TyKind.IntLit { elem = prim_ty(if any_u64 { TyKind.U64 } else { TyKind.I64 }); }
    guard is_array_lit_elem_kind(elem.kind) else { return record_node_ty(db, node_id, unknown_ty()); }
    var c = db.nodes[node_id].first;
    for step in n {
        guard c >= 0 && c < db.nodes.len else { break; }
        mark_coercion(db, c, elem.kind);
        c = db.nodes[c].next;
    }
    db.nodes[node_id].flags = db.nodes[node_id].flags | ARRAY_LIT_FLAG_SELF_TY;
    return record_node_ty(db, node_id, TypeDesc {
        kind:       if elem.kind == TyKind.U8 { TyKind.ByteSlice } else { TyKind.Slice },
        sym_id:     elem.sym_id,
        elem_kind:  elem.kind,
        is_const:   true,
        array_kind: ArrayKind.Fixed,
        static_len: array_lit_count(db, node_id, repeat, n),
        elem_const: elem.kind == TyKind.ByteSlice,
        ..
    });
}

fn infer_array_lit(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, expected: TypeDesc) -> TypeDesc {
    if !is_slice_or_buf_ty(expected.kind) && db.nodes[node_id].first >= 0 {
        return infer_array_lit_own(db, ctx, node_id);
    }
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
            mark_dest_coercion(db, val_n, elem_td.kind, vt.kind);
            infer_expr(db, ctx, cnt_n, unknown_ty());
        } else {
            var cur = db.nodes[node_id].first;
            for step in db.nodes.len {
                guard cur >= 0 && cur < db.nodes.len else { break; }
                let ct = infer_expr(db, ctx, cur, elem_td);
                mark_dest_coercion(db, cur, elem_td.kind, ct.kind);
                cur = db.nodes[cur].next;
            }
        }
    }
    return record_node_ty(db, node_id, expected);
}

fn infer_block_expr(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, expected: TypeDesc) -> TypeDesc {
    let saved = ctx.cur_depth;
    ctx.cur_depth = inc_i32(ctx.cur_depth);
    var cur = db.nodes[node_id].first;
    var last_ty = prim_ty(TyKind.Void);
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let nxt = db.nodes[cur].next;
        if nxt < 0 && !is_stmt_only_kind(db.nodes[cur].kind) {
            last_ty = infer_expr(db, ctx, cur, expected);
        } else {
            type_stmt(db, ctx, cur);
        }
        cur = nxt;
    }
    pop_scope(ctx, saved);
    ctx.cur_depth = saved;
    return record_node_ty(db, node_id, last_ty);
}

fn is_stmt_only_kind(k: AstKind) -> bool {
    if k == AstKind.LetDecl || k == AstKind.AssignStmt || k == AstKind.ReturnStmt { return true; }
    if k == AstKind.ForStmt || k == AstKind.WhileStmt || k == AstKind.LoopStmt { return true; }
    return k == AstKind.GuardStmt || k == AstKind.DeferStmt || k == AstKind.BreakStmt || k == AstKind.ContinueStmt;
}

fn infer_unary_expr(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, expected: TypeDesc) -> TypeDesc {
    let op = db.nodes[node_id].op_tok;
    let operand = db.nodes[node_id].first;
    if op == TOK_BANG {
        infer_expr(db, ctx, operand, prim_ty(TyKind.Bool));
        return record_node_ty(db, node_id, prim_ty(TyKind.Bool));
    }
    let st = infer_expr(db, ctx, operand, expected);
    if op == TOK_AMP {
        var rtd = st;
        rtd.is_ref = true;
        return record_node_ty(db, node_id, rtd);
    }
    if op == TOK_MINUS {
        if st.kind == TyKind.Bool || (is_int_ty(st.kind) && !is_signed_ty(st.kind)) {
            return record_node_ty(db, node_id, prim_ty(TyKind.Unsupported));
        }
        return record_node_ty(db, node_id, prim_ty(st.kind));
    }
    if op == TOK_TILDE {
        if st.kind == TyKind.Bool || is_float_ty(st.kind) {
            return record_node_ty(db, node_id, prim_ty(TyKind.Unsupported));
        }
        return record_node_ty(db, node_id, prim_ty(st.kind));
    }
    return record_node_ty(db, node_id, prim_ty(st.kind));
}

recursive fn infer_expr(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, expected: TypeDesc) -> TypeDesc {
    guard node_id >= 0 && node_id < db.nodes.len else { return unknown_ty(); }
    let k = db.nodes[node_id].kind;
    if k == AstKind.IntLit || k == AstKind.CharLit {
        let rk = if is_int_ty(expected.kind) || is_float_ty(expected.kind) { expected.kind } else { TyKind.IntLit };
        return record_node_ty(db, node_id, prim_ty(rk));
    }
    if k == AstKind.FloatLit {
        let rk = if is_float_ty(expected.kind) { expected.kind } else { TyKind.F64 };
        return record_node_ty(db, node_id, prim_ty(rk));
    }
    if k == AstKind.StringLit { return infer_string_lit_ty(db, node_id); }
    if k == AstKind.NullLit { return record_node_ty(db, node_id, if expected.kind == TyKind.Optional { expected } else { prim_ty(TyKind.Optional) }); }
    if k == AstKind.SelfExpr { return record_node_ty(db, node_id, unknown_ty()); }
    if k == AstKind.BoolLit { return record_node_ty(db, node_id, prim_ty(TyKind.Bool)); }
    if k == AstKind.ArrayLit { return infer_array_lit(db, ctx, node_id, expected); }
    if k == AstKind.Ident { return infer_ident_ty(db, ctx, node_id); }
    if k == AstKind.UnaryExpr { return infer_unary_expr(db, ctx, node_id, expected); }
    if k == AstKind.BinaryExpr { return infer_bin_expr(db, ctx, node_id, expected); }
    if k == AstKind.CastExpr {
        infer_expr(db, ctx, db.nodes[node_id].first, unknown_ty());
        let td = parse_type_desc(db, text_of(db, db.nodes[node_id].aux_span), db.nodes[node_id].aux_span.file_id);
        return record_node_ty(db, node_id, td);
    }
    if k == AstKind.IfExpr { return infer_if_expr(db, ctx, node_id, expected); }
    if k == AstKind.MatchStmt { return infer_match_expr(db, ctx, node_id, expected); }
    if k == AstKind.BlockExpr || k == AstKind.Block { return infer_block_expr(db, ctx, node_id, expected); }
    if k == AstKind.TrailingBlock {
        type_block(db, ctx, db.nodes[node_id].first);
        return record_node_ty(db, node_id, prim_ty(TyKind.Void));
    }
    if k == AstKind.FieldExpr { return infer_field_expr(db, ctx, node_id); }
    if k == AstKind.IndexExpr {
        let base = db.nodes[node_id].first;
        let idx = if base >= 0 { db.nodes[base].next } else { -1 };
        let bt = infer_expr(db, ctx, base, unknown_ty());
        infer_expr(db, ctx, idx, prim_ty(TyKind.I64));
        mark_index_coercion(db, idx);
        if bt.kind == TyKind.Slice {
            let ek = bt.elem_kind;
            if ek == TyKind.ByteSlice {
                return record_node_ty(db, node_id, TypeDesc { kind: TyKind.ByteSlice, elem_kind: TyKind.U8, is_const: true, array_kind: ArrayKind.Slice, .. });
            }
            return record_node_ty(db, node_id, TypeDesc { kind: ek, sym_id: bt.sym_id, is_const: bt.elem_const, .. });
        }
        return record_node_ty(db, node_id, prim_ty(TyKind.U8));
    }
    if k == AstKind.SliceExpr { return infer_slice_expr(db, ctx, node_id); }
    if k == AstKind.StructLit { return infer_struct_lit(db, ctx, node_id); }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr { return infer_call_expr(db, ctx, node_id, expected); }
    return record_node_ty(db, node_id, unknown_ty());
}

recursive fn compute_rhs_alias(db: const CompilerDb&, ctx: const TypeCtx&, rhs_id: i32) -> bool, i32 {
    guard rhs_id >= 0 && rhs_id < db.nodes.len else { return false, -1; }
    let rk = db.nodes[rhs_id].kind;
    if rk == AstKind.SliceExpr {
        let base = db.nodes[rhs_id].first;
        let _, root = compute_rhs_alias(db, ctx, base);
        return true, root;
    }
    if rk == AstKind.Ident {
        let ri = find_local(db, ctx, trim_ascii_ws(text_of(db, db.nodes[rhs_id].span)));
        if ri >= 0 {
            let r = if ctx.locals[ri].alias_root >= 0 { ctx.locals[ri].alias_root } else { ri };
            return ctx.locals[ri].is_slice_alias, r;
        }
    }
    if rk == AstKind.StringLit { return false, -2; }
    if rk == AstKind.IfExpr {
        let c = db.nodes[rhs_id].first;
        let t = if c >= 0 { db.nodes[c].next } else { -1 };
        let e = if t >= 0 { db.nodes[t].next } else { -1 };
        let ta, tr = compute_rhs_alias(db, ctx, t);
        let ea, er = compute_rhs_alias(db, ctx, e);
        return ta || ea, if tr >= 0 { tr } else { er };
    }
    return false, -1;
}

fn collect_rhs_ret_types(
    db:        const CompilerDb&,
    rhs_id:    i32,
    out_kinds: TyKind[>..]&,
    out_syms:  i32[>..]&,
    out_elems: TyKind[>..]&,
    out_tds:   TypeDesc[>..]&,
) {
    out_kinds.clear();
    out_syms.clear();
    out_elems.clear();
    out_tds.clear();
    guard rhs_id >= 0 && (db.nodes[rhs_id].kind == AstKind.CallExpr || db.nodes[rhs_id].kind == AstKind.UfcsCallExpr) else {
        return;
    }
    let rhs_name = trim_ascii_ws(text_of(db, db.nodes[rhs_id].span));
    let argc = count_call_args(db, rhs_id);
    let fn_node = find_fn_decl_in_file_argc(db, db.nodes[rhs_id].span.file_id, rhs_name, argc);
    if fn_node >= 0 {
        if db.nodes[fn_node].ret_count > 0 {
            var cur = db.nodes[fn_node].ret_start;
            for step in db.nodes[fn_node].ret_count {
                guard cur >= 0 && cur < db.nodes.len else { break; }
                let td = parse_type_desc(db, text_of(db, db.nodes[cur].span), db.nodes[cur].span.file_id);
                out_kinds.push(td.kind); out_syms.push(td.sym_id); out_elems.push(td.elem_kind); out_tds.push(td);
                cur = db.nodes[cur].next;
            }
            return;
        }
        let raw = trim_ascii_ws(text_of(db, db.nodes[fn_node].aux_span));
        let fid = db.nodes[fn_node].aux_span.file_id;
        var rest = raw;
        for step in inc_i64(raw.len) {
            if rest.len == 0 || rest == "void" { break; }
            let part, tail, has_comma = split_top_type_comma(rest);
            let td = parse_type_desc(db, part, fid);
            out_kinds.push(td.kind); out_syms.push(td.sym_id); out_elems.push(td.elem_kind); out_tds.push(td);
            if !has_comma { break; }
            rest = tail;
        }
    } else if is_read_u64le_builtin(rhs_name) {
        let u = prim_ty(TyKind.U64);
        let b = prim_ty(TyKind.Bool);
        out_kinds.push(TyKind.U64); out_syms.push(-1); out_elems.push(TyKind.Unknown); out_tds.push(u);
        out_kinds.push(TyKind.Bool); out_syms.push(-1); out_elems.push(TyKind.Unknown); out_tds.push(b);
    }
}

fn type_let_multi(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, rhs_id: i32) {
    var rks:   TyKind[>..]   = [];
    var rsyms: i32[>..]      = [];
    var rels:  TyKind[>..]   = [];
    var rtds:  TypeDesc[>..] = [];
    collect_rhs_ret_types(db, rhs_id, rks, rsyms, rels, rtds);
    let is_var = db.nodes[node_id].op_tok == TOK_VAR;
    if db.nodes[node_id].extra_count > 0 {
        var cur = db.nodes[node_id].extra_start;
        for idx in db.nodes[node_id].extra_count {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            let td = if idx < rtds.len { rtds[idx] } else { unknown_ty() };
            push_local(ctx, db.nodes[cur].span, td, is_var);
            cur = db.nodes[cur].next;
        }
        if rtds.len > 0 && rtds.len != db.nodes[node_id].extra_count {
            db.nodes[node_id].ty_kind = TyKind.Unsupported;
        }
        return;
    }
    let lhs_span = db.nodes[node_id].span;
    let raw = trim_ascii_ws(text_of(db, lhs_span));
    var rest = raw;
    var at_off = lhs_span.at;
    for idx in inc_i64(raw.len) {
        let part, tail, has_comma = split_at_str(rest, ",");
        let sp = Span { file_id: lhs_span.file_id, at: at_off, len: part.len as i32, line: lhs_span.line, col: lhs_span.col };
        let td = if idx < rtds.len { rtds[idx] } else { unknown_ty() };
        push_local(ctx, sp, td, is_var);
        if !has_comma { break; }
        at_off = add_i32(at_off, add_i32(part.len as i32, 1));
        rest = tail;
    }
}

fn named_const_is_u64(db: const CompilerDb&, node_id: i32, depth: i32) -> bool {
    var sid = db.nodes[node_id].ref_sym;
    if sid < 0 {
        sid = find_symbol_in_file(db, db.nodes[node_id].span.file_id, trim_ascii_ws(text_of(db, db.nodes[node_id].span)));
    }
    guard sid >= 0 && sid < db.symbols.len && db.symbols[sid].kind == SymKind.ConstSym else { return false; }
    let tsp = db.symbols[sid].type_span;
    if trim_ascii_ws(text_of(db, tsp)).len > 0 {
        return parse_type_desc(db, text_of(db, tsp), tsp.file_id).kind == TyKind.U64;
    }
    let decl = db.symbols[sid].decl_node;
    guard db.symbols[sid].is_const_global && decl >= 0 && decl < db.nodes.len else { return false; }
    return int_const_is_u64(db, db.nodes[decl].first, inc_i32(depth));
}

fn next_of(db: const CompilerDb&, node_id: i32) -> i32 {
    return if node_id >= 0 && node_id < db.nodes.len { db.nodes[node_id].next } else { -1 };
}

// The operands whose types decide a constant expression's: both of a
// binary operator, the left of a shift, the arms of an `if`, a block's one
// expression. A negated literal decides nothing: only -(2^63) is allowed of
// a u64 literal, and it is i64.min.
fn int_const_operands(db: const CompilerDb&, node_id: i32) -> i32, i32 {
    let k = db.nodes[node_id].kind;
    let a = db.nodes[node_id].first;
    let op = db.nodes[node_id].op_tok;
    if k == AstKind.UnaryExpr {
        let neg_lit = op == TOK_MINUS && a >= 0 && db.nodes[a].kind == AstKind.IntLit;
        return if neg_lit { -1 } else { a }, -1;
    }
    if k == AstKind.BinaryExpr {
        return a, if op == TOK_SHL || op == TOK_SHR { -1 } else { next_of(db, a) };
    }
    if k == AstKind.IfExpr { return next_of(db, a), next_of(db, next_of(db, a)); }
    let blk = if k == AstKind.Block { node_id } else if k == AstKind.BlockExpr { a } else { -1 };
    guard blk >= 0 && blk < db.nodes.len else { return -1, -1; }
    let inner = db.nodes[blk].first;
    return if next_of(db, inner) < 0 { inner } else { -1 }, -1;
}

fn int_lit_is_u64(db: const CompilerDb&, node_id: i32) -> bool {
    let v, ok = eval_int_literal_str(text_of(db, db.nodes[node_id].span));
    return ok && v > 0x7FFFFFFFFFFFFFFF;
}

// Whether an untyped integer constant expression is a u64 rather than an
// i64 (goose_spec.md §3.1, §6.2): a literal above i64.max is a u64 constant
// and the constants it meets adapt to it. A named constant without a
// written type is what its initializer is.
recursive fn int_const_is_u64(db: const CompilerDb&, node_id: i32, depth: i32 = 0) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len && depth < 32 else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.IntLit { return int_lit_is_u64(db, node_id); }
    if k == AstKind.Ident { return named_const_is_u64(db, node_id, depth); }
    let a, b = int_const_operands(db, node_id);
    return int_const_is_u64(db, a, inc_i32(depth)) || int_const_is_u64(db, b, inc_i32(depth));
}

// The type of an untyped integer constant where nothing gives it one: i64,
// or u64 for a u64 constant (goose_spec.md §3.1).
fn untyped_int_const_ty(db: const CompilerDb&, node_id: i32) -> TyKind {
    return if int_const_is_u64(db, node_id) { TyKind.U64 } else { TyKind.I64 };
}

fn type_let_stmt(db: CompilerDb&, ctx: TypeCtx&, node_id: i32) {
    let lhs_span = db.nodes[node_id].span;
    let ty_span = db.nodes[node_id].aux_span;
    let rhs_id = db.nodes[node_id].first;
    let has_ann = trim_ascii_ws(text_of(db, ty_span)).len > 0;
    let ann_ty = if has_ann { parse_type_desc(db, text_of(db, ty_span), ty_span.file_id) } else { unknown_ty() };
    let rt = infer_expr(db, ctx, rhs_id, ann_ty);
    if has_ann && (ann_ty.kind == TyKind.ByteBuf || ann_ty.is_buf || ann_ty.array_kind == ArrayKind.Fixed) && rhs_id >= 0 {
        let rk = db.nodes[rhs_id].kind;
        let rs = trim_ascii_ws(text_of(db, db.nodes[rhs_id].span));
        if (rk == AstKind.Ident && rs == "[]") || (rk == AstKind.ArrayLit && rs.len == 0) {
            record_node_ty(db, rhs_id, ann_ty);
        }
    }
    if has_ann && ((is_int_ty(ann_ty.kind) && is_int_or_lit(rt.kind)) || (is_float_ty(ann_ty.kind) && (is_int_or_lit(rt.kind) || is_float_ty(rt.kind)))) {
        mark_coercion(db, rhs_id, ann_ty.kind);
    }
    let lhs_raw = trim_ascii_ws(text_of(db, lhs_span));
    if (db.nodes[node_id].extra_flags & LET_FLAG_MULTI) != 0 || slice_find(lhs_raw, ",") >= 0 {
        type_let_multi(db, ctx, node_id, rhs_id);
        return;
    }
    let final_ty = if has_ann {
        ann_ty
    } else if rt.kind == TyKind.IntLit {
        prim_ty(untyped_int_const_ty(db, rhs_id))
    } else {
        rt
    };
    db.nodes[node_id].ty_kind = final_ty.kind;
    db.nodes[node_id].ty_sym = final_ty.sym_id;
    db.nodes[node_id].elem_ty = final_ty.elem_kind;
    let is_alias, aroot = compute_rhs_alias(db, ctx, rhs_id);
    push_local(ctx, lhs_span, final_ty, db.nodes[node_id].op_tok == TOK_VAR, is_alias, aroot);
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
    let ok_base = lidx >= 0 && ctx.locals[lidx].ty.kind == TyKind.Struct
        && (ctx.locals[lidx].is_var || (ctx.locals[lidx].ty.is_ref && !ctx.locals[lidx].ty.is_const));
    let struct_sym = if ok_base { ctx.locals[lidx].ty.sym_id } else { -1 };
    var f_node: i32 = -1;
    var ftd = unknown_ty();
    var is_ro = false;
    if ok_base {
        f_node, ftd, is_ro = find_struct_field_ex(db, struct_sym, field);
    }
    let ok_field = f_node >= 0 && !is_ro && ftd.kind != TyKind.Unsupported && ftd.kind != TyKind.Unknown;
    if ok_field {
        db.nodes[node_id].flags = db.nodes[node_id].flags | ASSIGN_FLAG_FIELD;
        db.nodes[node_id].ty_kind = ftd.kind;
        db.nodes[node_id].ty_sym = struct_sym;
        db.nodes[node_id].array_kind = ftd.array_kind;
        db.nodes[node_id].arr_len = ftd.static_len;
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
    if ok_field { mark_dest_coercion(db, rhs, ftd.kind, rt.kind); }
}

fn type_index_assign_stmt(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, op: u8, rhs: i32) {
    let base = if rhs >= 0 { db.nodes[rhs].next } else { -1 };
    let idx = if base >= 0 { db.nodes[base].next } else { -1 };
    guard base >= 0 && idx >= 0 else {
        db.nodes[node_id].ty_kind = TyKind.Unsupported;
        return;
    }
    let bt = infer_expr(db, ctx, base, unknown_ty());
    infer_expr(db, ctx, idx, prim_ty(TyKind.I64));
    mark_index_coercion(db, idx);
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
        mark_dest_coercion(db, rhs, elem_td.kind, rt.kind);
    }
}

fn type_multi_assign_stmt(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, lhs: const u8[:], rhs: i32) {
    if rhs >= 0 { infer_expr(db, ctx, rhs, unknown_ty()); }
    var rks:   TyKind[>..]   = [];
    var rsyms: i32[>..]      = [];
    var rels:  TyKind[>..]   = [];
    var rtds:  TypeDesc[>..] = [];
    collect_rhs_ret_types(db, rhs, rks, rsyms, rels, rtds);
    var tcount: i32 = 0;
    if db.nodes[node_id].extra_count > 0 {
        var cur = db.nodes[node_id].extra_start;
        for idx in db.nodes[node_id].extra_count {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            let tname = trim_ascii_ws(text_of(db, db.nodes[cur].span));
            let lidx = find_local(db, ctx, tname);
            if lidx < 0 || !ctx.locals[lidx].is_var {
                db.nodes[node_id].flags = db.nodes[node_id].flags | ASSIGN_FLAG_IMMUT;
            } else if idx == 0 {
                db.nodes[node_id].ty_kind = ctx.locals[lidx].ty.kind;
            }
            tcount = inc_i32(tcount);
            cur = db.nodes[cur].next;
        }
    } else {
        var rest = lhs;
        for idx in inc_i64(lhs.len) {
            let part, tail, has_comma = split_at_str(rest, ",");
            let tname = trim_ascii_ws(part);
            let lidx = find_local(db, ctx, tname);
            if lidx < 0 || !ctx.locals[lidx].is_var {
                db.nodes[node_id].flags = db.nodes[node_id].flags | ASSIGN_FLAG_IMMUT;
            } else if idx == 0 {
                db.nodes[node_id].ty_kind = ctx.locals[lidx].ty.kind;
            }
            tcount = inc_i32(tcount);
            if !has_comma { break; }
            rest = tail;
        }
    }
    if rtds.len > 0 && rtds.len != tcount {
        db.nodes[node_id].ty_kind = TyKind.Unsupported;
    }
}

// The name a place starts with: `gp` of `gp.x`, `buf` of `buf[i]`.
fn place_root_name(t: const u8[:]) -> const u8[:] {
    let s = trim_ascii_ws(t);
    var n: i64 = 0;
    for b in s {
        let ok = (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_' || b == ':';
        if !ok { break; }
        n = inc_i64(n);
    }
    return s[..n];
}

// The first target of an assignment that writes a global variable, a place
// whose root no local binds and names one (`counter += 1`, `gp.x = 3`,
// `buf[0] = 1`); "" if none.
fn assign_global_target(db: const CompilerDb&, ctx: const TypeCtx&, node_id: i32) -> const u8[:] {
    let fid = db.nodes[node_id].span.file_id;
    var rest = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    for step in inc_i64(rest.len) {
        let part, tail, has_comma = split_at_str(rest, ",");
        let root = place_root_name(part);
        let sym = if root.len > 0 && find_local(db, ctx, root) < 0 { find_symbol_in_file(db, fid, root) } else { -1 };
        if sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym && db.symbols[sym].is_var { return root; }
        if !has_comma { break; }
        rest = tail;
    }
    return "";
}

fn type_assign_stmt(db: CompilerDb&, ctx: TypeCtx&, node_id: i32) {
    let lhs = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let op = db.nodes[node_id].op_tok;
    let rhs = db.nodes[node_id].first;
    if assign_global_target(db, ctx, node_id).len > 0 {
        db.nodes[node_id].flags = db.nodes[node_id].flags | ASSIGN_FLAG_GLOBAL;
    }
    if (db.nodes[node_id].flags & ASSIGN_FLAG_INDEX) != 0 {
        type_index_assign_stmt(db, ctx, node_id, op, rhs);
        return;
    }
    if (db.nodes[node_id].flags & ASSIGN_FLAG_MULTI) != 0 || slice_find(lhs, ",") >= 0 {
        type_multi_assign_stmt(db, ctx, node_id, lhs, rhs);
        return;
    }
    if slice_find(lhs, ".") >= 0 {
        type_field_assign_stmt(db, ctx, node_id, lhs, op, rhs);
        return;
    }
    let lidx = find_local(db, ctx, lhs);
    let fid = db.nodes[node_id].span.file_id;
    let is_ref_write = lidx >= 0 && ctx.locals[lidx].ty.is_ref && !ctx.locals[lidx].ty.is_const;
    if (lidx >= 0 && !ctx.locals[lidx].is_var && !is_ref_write)
        || (lidx < 0 && find_symbol_in_file(db, fid, lhs) >= 0) {
        db.nodes[node_id].flags = db.nodes[node_id].flags | ASSIGN_FLAG_IMMUT;
    }
    let lty = if lidx >= 0 { ctx.locals[lidx].ty } else { unknown_ty() };
    db.nodes[node_id].ty_kind = lty.kind;
    db.nodes[node_id].array_kind = lty.array_kind;
    db.nodes[node_id].arr_len = lty.static_len;
    if rhs < 0 { return; }
    if op == TOK_ASSIGN && lidx >= 0 {
        let is_alias, aroot = compute_rhs_alias(db, ctx, rhs);
        if is_alias || aroot >= 0 {
            ctx.locals[lidx].is_slice_alias = is_alias;
            ctx.locals[lidx].alias_root = aroot;
        }
    }
    if op == TOK_SHLEQ || op == TOK_SHREQ {
        infer_expr(db, ctx, rhs, unknown_ty());
        return;
    }
    let rt = infer_expr(db, ctx, rhs, lty);
    mark_dest_coercion(db, rhs, lty.kind, rt.kind);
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
        if (is_int_ty(exp.kind) && is_int_or_lit(rt.kind)) || (is_float_ty(exp.kind) && (is_int_or_lit(rt.kind) || is_float_ty(rt.kind))) {
            mark_coercion(db, cur, exp.kind);
        }
        cur = db.nodes[cur].next;
    }
}

fn bind_for_locals(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, elem_ty: TypeDesc) {
    if db.nodes[node_id].extra_count > 0 {
        var b = db.nodes[node_id].extra_start;
        for bi in db.nodes[node_id].extra_count {
            guard b >= 0 && b < db.nodes.len else { break; }
            var bty = if bi == 0 { elem_ty } else { prim_ty(TyKind.I64) };
            let ann = trim_ascii_ws(text_of(db, db.nodes[b].aux_span));
            if ann.len > 0 {
                bty = parse_type_desc(db, ann, db.nodes[b].aux_span.file_id);
            }
            if (db.nodes[b].extra_flags & PARAM_FLAG_VAR) != 0 {
                bty.is_ref = true;
            }
            if bi == 0 {
                db.nodes[node_id].ty_kind = bty.kind;
                db.nodes[node_id].ty_sym = bty.sym_id;
            }
            push_local(ctx, db.nodes[b].span, bty, false);
            b = db.nodes[b].next;
        }
        if db.nodes[node_id].extra_count >= 2 && (db.nodes[node_id].flags & FOR_FLAG_ELEM) != 0 {
            db.nodes[node_id].flags = db.nodes[node_id].flags | FOR_FLAG_ELEM_IDX;
        }
        return;
    }
    let var_name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let braw, iraw, has_comma = split_at_str(var_name, ",");
    if has_comma && (db.nodes[node_id].flags & FOR_FLAG_ELEM) != 0 && slice_find(iraw, ",") < 0 {
        db.nodes[node_id].flags = db.nodes[node_id].flags | FOR_FLAG_ELEM_IDX;
        var bclean = trim_ascii_ws(braw);
        if bclean.len > 1 && bclean[0] == '&' { bclean = trim_ascii_ws(bclean[1..]); }
        let bsp = put_text_at(db, bclean, db.nodes[node_id].span.file_id, db.nodes[node_id].span.line, db.nodes[node_id].span.col);
        let isp = put_text_at(db, trim_ascii_ws(iraw), db.nodes[node_id].span.file_id, db.nodes[node_id].span.line, db.nodes[node_id].span.col);
        db.nodes[node_id].ty_kind = elem_ty.kind;
        db.nodes[node_id].ty_sym = elem_ty.sym_id;
        push_local(ctx, bsp, elem_ty, false);
        push_local(ctx, isp, prim_ty(TyKind.I64), false);
    } else {
        let vname, vtype, has_col = split_at_str(var_name, ":");
        var v_ty = elem_ty;
        if has_col {
            v_ty = parse_type_desc(db, vtype, db.nodes[node_id].span.file_id);
        }
        var vclean = trim_ascii_ws(vname);
        if vclean.len > 1 && vclean[0] == '&' { vclean = trim_ascii_ws(vclean[1..]); }
        let vsp = put_text_at(db, vclean, db.nodes[node_id].span.file_id, db.nodes[node_id].span.line, db.nodes[node_id].span.col);
        db.nodes[node_id].ty_kind = v_ty.kind;
        db.nodes[node_id].ty_sym = v_ty.sym_id;
        push_local(ctx, vsp, v_ty, false);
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
                TypeDesc { kind: it.elem_kind, sym_id: it.sym_id, is_const: it.elem_const, .. }
            } else {
                prim_ty(TyKind.U8)
            };
        } else {
            db.nodes[node_id].flags = db.nodes[node_id].flags | FOR_FLAG_RANGE;
            v_ty = if is_int_ty(it.kind) { it } else { prim_ty(TyKind.I64) };
        }
    }
    bind_for_locals(db, ctx, node_id, v_ty);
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
    if k == AstKind.BreakStmt {
        if db.nodes[node_id].first >= 0 { infer_expr(db, ctx, db.nodes[node_id].first, unknown_ty()); }
        return;
    }
    if k == AstKind.ForStmt { type_for_stmt(db, ctx, node_id); return; }
    if k == AstKind.IfStmt { type_if_stmt(db, ctx, node_id, false); return; }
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
    if k == AstKind.LoopStmt || k == AstKind.BlockExpr || k == AstKind.Block {
        type_block(db, ctx, if k == AstKind.LoopStmt { db.nodes[node_id].first } else { node_id });
        return;
    }
    if k == AstKind.MatchStmt {
        infer_match_expr(db, ctx, node_id, unknown_ty());
        return;
    }
    if !is_stmt_only_kind(k) {
        infer_expr(db, ctx, node_id, unknown_ty());
    }
}

// An `if` statement; one in tail position (`in_tail`) gives the function's
// value, so each branch's last statement is typed as the result is.
recursive fn type_if_stmt(db: CompilerDb&, ctx: TypeCtx&, node_id: i32, in_tail: bool) {
    let cond_n = db.nodes[node_id].first;
    let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
    infer_expr(db, ctx, cond_n, prim_ty(TyKind.Bool));
    type_block(db, ctx, then_n, in_tail);
    if else_n >= 0 {
        if db.nodes[else_n].kind == AstKind.IfStmt { type_if_stmt(db, ctx, else_n, in_tail); }
        else { type_block(db, ctx, else_n, in_tail); }
    }
}

// The last statement of a function body, or of a branch of an `if` that is
// one: an expression is the function's result; an `if` is typed through to
// its branches' last statements (it has no type of its own to infer).
recursive fn type_tail_stmt(db: CompilerDb&, ctx: TypeCtx&, node_id: i32) {
    let k = db.nodes[node_id].kind;
    if k == AstKind.IfStmt { type_if_stmt(db, ctx, node_id, true); return; }
    if is_stmt_only_kind(k) { type_stmt(db, ctx, node_id); return; }
    let exp = TypeDesc { kind: ctx.ret_kinds[0], sym_id: ctx.ret_syms[0], elem_kind: ctx.ret_elems[0], .. };
    let rt = infer_expr(db, ctx, node_id, exp);
    if (is_int_ty(exp.kind) && is_int_or_lit(rt.kind)) || (is_float_ty(exp.kind) && (is_int_or_lit(rt.kind) || is_float_ty(rt.kind))) {
        mark_coercion(db, node_id, exp.kind);
    }
}

recursive fn type_block(db: CompilerDb&, ctx: TypeCtx&, block_id: i32, in_tail: bool = false) {
    guard block_id >= 0 && block_id < db.nodes.len else { return; }
    let saved = ctx.cur_depth;
    ctx.cur_depth = inc_i32(ctx.cur_depth);
    let is_tail = in_tail || (ctx.fn_node >= 0 && db.nodes[block_id].parent == ctx.fn_node);
    var cur = db.nodes[block_id].first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let nxt = db.nodes[cur].next;
        if nxt < 0 && is_tail && ctx.ret_kinds.len == 1 {
            type_tail_stmt(db, ctx, cur);
        } else {
            type_stmt(db, ctx, cur);
        }
        cur = nxt;
    }
    pop_scope(ctx, saved);
    ctx.cur_depth = saved;
}

fn type_check_function(db: CompilerDb&, fn_node: i32) {
    var locals:  ScopeEntry[>..] = [];
    var rks:     TyKind[>..]     = [];
    var rsyms:   i32[>..]        = [];
    var r_elems: TyKind[>..]     = [];
    var ctx = TypeCtx {
        locals:    locals,
        ret_kinds: rks,
        ret_syms:  rsyms,
        ret_elems: r_elems,
        cur_depth: 0,
        file_id:   db.nodes[fn_node].span.file_id,
        fn_node:   fn_node,
    };
    parse_ret_type_list_fn(db, fn_node, ctx.ret_kinds, ctx.ret_syms, ctx.ret_elems);
    var child = db.nodes[fn_node].first;
    var body_n: i32 = -1;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            let td = parse_type_desc(db, text_of(db, db.nodes[child].aux_span), db.nodes[child].aux_span.file_id);
            db.nodes[child].ty_kind = td.kind;
            db.nodes[child].ty_sym = td.sym_id;
            // A default is a value of its parameter's type (goose_spec.md §7.1),
            // written at each call that leaves the parameter out.
            let def_n = db.nodes[child].first;
            if def_n >= 0 {
                let dt = infer_expr(db, ctx, def_n, td);
                if (is_int_ty(td.kind) && is_int_or_lit(dt.kind)) || (is_float_ty(td.kind) && (is_int_or_lit(dt.kind) || is_float_ty(dt.kind))) {
                    mark_coercion(db, def_n, td.kind);
                }
            }
            let p_mut = (db.nodes[child].extra_flags & PARAM_FLAG_VAR) != 0;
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
    var ctx = TypeCtx {
        locals:    locals,
        ret_kinds: rks,
        ret_syms:  rsyms,
        ret_elems: r_elems,
        cur_depth: 0,
        file_id:   db.nodes[cur].span.file_id,
    };
    let k = db.nodes[cur].kind;
    if k == AstKind.ConstDecl || k == AstKind.LetDecl {
        let rhs = db.nodes[cur].first;
        guard rhs >= 0 else { return; }
        let td = parse_type_desc(db, text_of(db, db.nodes[cur].aux_span), db.nodes[cur].aux_span.file_id);
        let exp = if td.kind == TyKind.Void { unknown_ty() } else { td };
        let rt = infer_expr(db, ctx, rhs, exp);
        if (is_int_ty(exp.kind) && is_int_or_lit(rt.kind)) || (is_float_ty(exp.kind) && (is_int_or_lit(rt.kind) || is_float_ty(rt.kind))) {
            mark_coercion(db, rhs, exp.kind);
        }
        return;
    }
    if k == AstKind.StructDecl {
        var f = db.nodes[cur].first;
        for step in db.nodes.len {
            guard f >= 0 && f < db.nodes.len else { break; }
            if db.nodes[f].kind == AstKind.FieldDecl && db.nodes[f].first >= 0 {
                let ftd = parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
                let rt = infer_expr(db, ctx, db.nodes[f].first, ftd);
                if (is_int_ty(ftd.kind) && is_int_or_lit(rt.kind)) || (is_float_ty(ftd.kind) && (is_int_or_lit(rt.kind) || is_float_ty(rt.kind))) {
                    mark_coercion(db, db.nodes[f].first, ftd.kind);
                }
            }
            f = db.nodes[f].next;
        }
    }
}

// Types every global's initializer and struct field default; true if an
// initializer's type changed. A field default, a size or a pattern may name
// a constant declared after it (goose_spec.md §11.1), whose type the next
// pass has.
fn type_check_globals_pass(db: CompilerDb&) -> bool {
    var changed = false;
    for fi in db.files.len {
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            let k = db.nodes[cur].kind;
            if k == AstKind.ConstDecl || k == AstKind.LetDecl || k == AstKind.StructDecl {
                let rhs = if k == AstKind.StructDecl { -1 } else { db.nodes[cur].first };
                let before = if rhs >= 0 { db.nodes[rhs].ty_kind } else { TyKind.Unknown };
                let before_sym = if rhs >= 0 { db.nodes[rhs].ty_sym } else { -1 };
                type_check_const_and_struct(db, cur);
                if rhs >= 0 && (db.nodes[rhs].ty_kind != before || db.nodes[rhs].ty_sym != before_sym) { changed = true; }
            }
            cur = db.nodes[cur].next;
        }
    }
    return changed;
}

fn type_check_all_functions(db: CompilerDb&) {
    for pass in 8 {
        if !type_check_globals_pass(db) { break; }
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
