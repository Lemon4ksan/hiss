// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Function/type validation, --fn filtering with transitive closure,
// namespace/type-aware overload resolution, cycle detection, may-abort
// fixpoint, and topological ordering.

import std;
import model.db;
import config.loader;
import sema.types;

struct FnPlan {
    fn_node:          i32       = -1,
    fn_sym:           i32       = -1,
    file_id:          i32       = -1,
    body_node:        i32       = -1,
    ret_is_void:      bool      = false,
    ret_count:        i32       = 0,
    mut_ref_count:    i32       = 0,
    may_abort:        bool      = false,
    selected:         bool      = true,
    skipped:          bool      = false,
    skip_reason:      u8[..256] = [],
    skip_line:        i32       = 0,
    skip_col:         i32       = 0,
    visit_state:      u8        = 0,
    topo_order:       i32       = -1,
    callee_start:     i32       = 0,
    callee_count:     i32       = 0,
    mangle_arity:     bool      = false,
    mangle_types:     bool      = false,
    mono_name:        u8[..128] = [],
    is_mono:          bool      = false,
    is_recursive:     bool      = false,
    is_inline:        bool      = false,
    is_simd:          bool      = false,
    has_float:        bool      = false,
    uses_long_return: bool      = false,
    // hiss lean --io: an I/O builtin in the body or a callee, so `IO`.
    uses_io: bool = false,
    // An extern fn whose calls hiss writes as a Hiss builtin (Hiss.popcount):
    // not declared, and reported as such (check_extern_header).
    builtin_extern: bool = false,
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
    allow_io:       bool = false,
    // hiss lean --fn: only the selected functions and what they use.
    fn_filtered: bool = false,
}

fn is_scalar_ty_kind(k: TyKind) -> bool {
    return k == TyKind.Bool || is_int_ty(k) || is_float_ty(k);
}

fn is_bounded_arr_kind(ak: ArrayKind) -> bool {
    return ak == ArrayKind.Bounded || ak == ArrayKind.StaticCap;
}

fn is_enum_or_variant_ty(k: TyKind) -> bool {
    return k == TyKind.Enum || k == TyKind.Variant;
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

// An enum hiss declares as an inductive type: one with variants (Lean
// derives no Inhabited for one without), each payload field of a type hiss
// translates.
recursive fn enum_is_supported(db: const CompilerDb&, sym_id: i32, depth: i32) -> bool {
    guard depth < 16 && sym_id >= 0 && sym_id < db.symbols.len else { return false; }
    let node_id = db.symbols[sym_id].decl_node;
    guard node_id >= 0 && node_id < db.nodes.len && db.nodes[node_id].first >= 0 else { return false; }
    var f = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        let pf = db.nodes[f].first;
        var cur = pf;
        for ps in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            if db.nodes[cur].kind == AstKind.FieldDecl {
                let ftd = parse_type_desc(db, text_of(db, db.nodes[cur].aux_span), db.nodes[cur].aux_span.file_id);
                if ftd.is_ref || !is_supported_value_ty(db, ftd, inc_i32(depth)) {
                    return false;
                }
            }
            cur = db.nodes[cur].next;
        }
        f = db.nodes[f].next;
    }
    return true;
}

recursive fn is_supported_slice_elem(db: const CompilerDb&, td: TypeDesc, depth: i32) -> bool {
    guard depth < 16 else { return false; }
    if is_scalar_ty_kind(td.elem_kind) || td.elem_kind == TyKind.ByteSlice { return true; }
    if td.elem_kind == TyKind.ByteBuf || td.elem_kind == TyKind.Slice { return true; }
    if td.elem_kind == TyKind.Enum {
        return td.sym_id >= 0 && enum_is_supported(db, td.sym_id, inc_i32(depth));
    }
    if td.elem_kind == TyKind.Struct {
        return td.sym_id >= 0 && struct_is_supported(db, td.sym_id, inc_i32(depth));
    }
    return false;
}

recursive fn is_supported_value_ty(db: const CompilerDb&, td: TypeDesc, depth: i32) -> bool {
    guard depth < 16 else { return false; }
    if is_scalar_ty_kind(td.kind) { return true; }
    if td.kind == TyKind.ByteSlice { return !td.is_ref; }
    if td.kind == TyKind.Slice {
        if td.array_kind == ArrayKind.Fixed || td.is_buf {
            return is_supported_slice_elem(db, td, depth);
        }
        return !td.is_ref && is_supported_slice_elem(db, td, depth);
    }
    if td.kind == TyKind.ByteBuf { return true; }
    // A variant type (`Shape.Circle`, goose_spec.md §8.2) is a struct-like
    // type of its own; Lean has none for it (`Shape.Circle` is the
    // constructor), so it is supported nowhere a type is written.
    if td.kind == TyKind.Enum {
        return td.sym_id >= 0 && enum_is_supported(db, td.sym_id, inc_i32(depth));
    }
    if td.kind == TyKind.Struct {
        return td.sym_id >= 0 && struct_is_supported(db, td.sym_id, inc_i32(depth));
    }
    return false;
}

// A struct, or a variant's payload, whose fields hiss translates. Not
// another symbol a literal's name finds (a type alias of a struct).
recursive fn struct_is_supported(db: const CompilerDb&, sym_id: i32, depth: i32) -> bool {
    guard depth < 16 && sym_id >= 0 && sym_id < db.symbols.len else { return false; }
    let sk = db.symbols[sym_id].kind;
    guard sk == SymKind.StructSym || sk == SymKind.VariantSym else { return false; }
    let node_id = db.symbols[sym_id].decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    var f = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl {
            if (db.nodes[f].extra_flags & PARAM_FLAG_PAD_FIELD) != 0 {
                f = db.nodes[f].next;
                continue;
            }
            let ftd = parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
            if ftd.is_ref || !is_supported_value_ty(db, ftd, inc_i32(depth)) {
                return false;
            }
        }
        f = db.nodes[f].next;
    }
    return true;
}

// Whether hiss declares a type alias, as an `abbrev` of what it names: a
// type hiss translates, not a reference. A use of it may still be
// unsupported (alias_target_desc).
fn alias_is_declared(db: const CompilerDb&, sym: i32) -> bool {
    guard sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.TypeAliasSym else { return false; }
    let tsp = db.symbols[sym].type_span;
    let td = parse_type_desc(db, text_of(db, tsp), tsp.file_id);
    return !td.is_ref && is_supported_value_ty(db, td, 0);
}

// The variant a literal builds (`Shape.Circle { r: 1 }`), or -1.
fn variant_lit_sym(db: const CompilerDb&, lit: i32) -> i32 {
    let sp = db.nodes[lit].span;
    let sym = find_symbol_in_file(db, sp.file_id, trim_ascii_ws(text_of(db, sp)));
    return if sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.VariantSym { sym } else { -1 };
}

// The declaration of the struct, or of the variant, a literal builds, or -1.
fn struct_lit_decl(db: const CompilerDb&, lit: i32) -> i32 {
    var sym = db.nodes[lit].ty_sym;
    if sym < 0 || sym >= db.symbols.len || db.symbols[sym].kind != SymKind.StructSym {
        let sp = db.nodes[lit].span;
        sym = find_symbol_in_file(db, sp.file_id, trim_ascii_ws(text_of(db, sp)));
    }
    guard sym >= 0 && sym < db.symbols.len else { return -1; }
    guard db.symbols[sym].kind == SymKind.StructSym || db.symbols[sym].kind == SymKind.VariantSym else { return -1; }
    let decl = db.symbols[sym].decl_node;
    return if decl >= 0 && decl < db.nodes.len { decl } else { -1 };
}

fn lit_names_field(db: const CompilerDb&, lit: i32, fname: const u8[:]) -> bool {
    var cur = db.nodes[lit].first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.FieldDecl && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == fname {
            return true;
        }
        cur = db.nodes[cur].next;
    }
    return false;
}

// Whether a literal ending in `..` gives declared field `f` its type's
// default value: a field the literal leaves out that declares no default
// (goose_spec.md §4.2).
fn rest_field_is_filled(db: const CompilerDb&, lit: i32, f: i32) -> bool {
    guard (db.nodes[lit].flags & STRUCT_LIT_HAS_REST) != 0 else { return false; }
    guard db.nodes[f].kind == AstKind.FieldDecl && (db.nodes[f].extra_flags & PARAM_FLAG_PAD_FIELD) == 0 else { return false; }
    return db.nodes[f].first < 0 && !lit_names_field(db, lit, trim_ascii_ws(text_of(db, db.nodes[f].span)));
}

// A name in a field default that hiss writes in the structure declaration:
// a string, `default<T>()` of a type whose default value Lean gets right, or
// a constant the module declares before its types (const_is_early; other
// constants and functions come after them).
fn ident_default_in_structure(db: const CompilerDb&, node_id: i32, depth: i32) -> bool {
    let sp = db.nodes[node_id].span;
    let txt = trim_ascii_ws(text_of(db, sp));
    guard txt.len > 0 else { return false; }
    if txt[0] == '"' { return true; }
    if slice_starts_with(txt, "default<") {
        let tsp = db.nodes[node_id].aux_span;
        let td = parse_type_desc(db, text_of(db, tsp), tsp.file_id);
        return td.kind != TyKind.Unknown && td.kind != TyKind.Unsupported && default_value_is_exact(db, td, inc_i32(depth));
    }
    let sym = find_symbol_in_file(db, sp.file_id, txt);
    return const_is_declared(db, sym) && !const_is_late(db, sym);
}

// A literal: an integer, character, bool, float or string.
fn is_literal_kind(k: AstKind) -> bool {
    return k == AstKind.IntLit || k == AstKind.CharLit || k == AstKind.BoolLit || k == AstKind.FloatLit || k == AstKind.StringLit;
}

// `E.V` of an enum's variant.
fn is_enum_variant_expr(db: const CompilerDb&, node_id: i32) -> bool {
    let a = db.nodes[node_id].first;
    guard a >= 0 && a < db.nodes.len && db.nodes[a].kind == AstKind.Ident else { return false; }
    let esym = find_symbol_in_file(db, db.nodes[a].span.file_id, trim_ascii_ws(text_of(db, db.nodes[a].span)));
    return esym >= 0 && esym < db.symbols.len && db.symbols[esym].kind == SymKind.EnumSym;
}

// Whether hiss writes a field's default in the structure declaration
// (goose_spec.md §3.2). Lean evaluates it there, outside `do`, after the
// scalar constants and before array constants and functions: literals,
// such names (ident_default_in_structure), enum variants, and operators,
// casts, array and struct literals over them that cannot abort. Any other
// default is left out of the declaration: a literal that leaves its field
// out, and a default value of its struct, skip their function.
recursive fn default_in_structure(db: const CompilerDb&, node_id: i32, depth: i32) -> bool {
    guard depth < 16 && node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if is_literal_kind(k) { return true; }
    if k == AstKind.Ident { return ident_default_in_structure(db, node_id, depth); }
    if k == AstKind.FieldExpr { return is_enum_variant_expr(db, node_id); }
    let op = db.nodes[node_id].op_tok;
    let is_op = k == AstKind.UnaryExpr || k == AstKind.CastExpr || (k == AstKind.BinaryExpr && op != TOK_DIV && op != TOK_MOD);
    guard is_op || k == AstKind.ArrayLit || k == AstKind.StructLit || k == AstKind.FieldDecl else { return false; }
    // A struct literal in a default leaves Lean nothing to fill wrongly either.
    if k == AstKind.StructLit && lit_left_out_field(db, node_id, inc_i32(depth)) >= 0 { return false; }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if !default_in_structure(db, child, inc_i32(depth)) { return false; }
        child = db.nodes[child].next;
    }
    return true;
}

// Whether Lean's `default` of a type is its Goose default value
// (goose_spec.md §4.2). A structure has the field defaults its declaration
// has (default_in_structure), but an enum's first variant gets `default`
// for every payload field, whatever default the payload declares.
recursive fn default_value_is_exact(db: const CompilerDb&, td: TypeDesc, depth: i32) -> bool {
    guard depth < 16 else { return false; }
    if td.kind == TyKind.Slice {
        guard td.array_kind == ArrayKind.Fixed else { return true; }
        return default_value_is_exact(db, TypeDesc { kind: td.elem_kind, sym_id: td.sym_id, .. }, inc_i32(depth));
    }
    guard td.kind == TyKind.Struct || td.kind == TyKind.Enum else { return true; }
    guard td.sym_id >= 0 && td.sym_id < db.symbols.len else { return false; }
    let decl = db.symbols[td.sym_id].decl_node;
    guard decl >= 0 && decl < db.nodes.len else { return false; }
    // A struct's fields, or the payload of an enum's first variant.
    var f = if td.kind == TyKind.Struct { db.nodes[decl].first } else if db.nodes[decl].first >= 0 { db.nodes[db.nodes[decl].first].first } else { -1 };
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl && (db.nodes[f].extra_flags & PARAM_FLAG_PAD_FIELD) == 0 {
            let def_n = db.nodes[f].first;
            let fsp = db.nodes[f].aux_span;
            if def_n >= 0 {
                if td.kind == TyKind.Enum || !default_in_structure(db, def_n, inc_i32(depth)) { return false; }
            } else if !default_value_is_exact(db, parse_type_desc(db, text_of(db, fsp), fsp.file_id), inc_i32(depth)) {
                return false;
            }
        }
        f = db.nodes[f].next;
    }
    return true;
}

// The first field a literal leaves Lean to fill wrongly, or -1: a `..`
// field whose type's default value Lean gets wrong, or a field left out
// whose default the structure does not declare. Both skip the function.
recursive fn lit_left_out_field(db: const CompilerDb&, lit: i32, depth: i32 = 0) -> i32 {
    let decl = struct_lit_decl(db, lit);
    guard decl >= 0 else { return -1; }
    // A variant's constructor declares none of the payload's defaults.
    let declares = variant_lit_sym(db, lit) < 0;
    var f = db.nodes[decl].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        let fsp = db.nodes[f].aux_span;
        if rest_field_is_filled(db, lit, f) && !default_value_is_exact(db, parse_type_desc(db, text_of(db, fsp), fsp.file_id), depth) {
            return f;
        }
        let def_n = db.nodes[f].first;
        let named = lit_names_field(db, lit, trim_ascii_ws(text_of(db, db.nodes[f].span)));
        if db.nodes[f].kind == AstKind.FieldDecl && def_n >= 0 && !named && !(declares && default_in_structure(db, def_n, depth)) { return f; }
        f = db.nodes[f].next;
    }
    return -1;
}

fn is_supported_param_ty(db: const CompilerDb&, td: TypeDesc) -> bool {
    if td.kind == TyKind.ByteBuf {
        if td.array_kind == ArrayKind.StaticCap || td.array_kind == ArrayKind.Bounded {
            return !td.is_const || !td.is_ref;
        }
        return td.is_ref && !td.is_const;
    }
    if td.kind == TyKind.ByteSlice {
        if td.array_kind == ArrayKind.Fixed { return true; }
        return !td.is_ref;
    }
    if td.kind == TyKind.Slice {
        if td.array_kind == ArrayKind.Fixed { return is_supported_slice_elem(db, td, 0); }
        if td.is_buf {
            if is_bounded_arr_kind(td.array_kind) && !td.is_ref {
                return is_supported_slice_elem(db, td, 0);
            }
            return td.is_ref && !td.is_const && is_supported_slice_elem(db, td, 0);
        }
        return !td.is_ref && is_supported_slice_elem(db, td, 0);
    }
    if td.is_ref {
        if td.is_const {
            return td.kind == TyKind.Struct && td.sym_id >= 0 && struct_is_supported(db, td.sym_id, 0);
        }
        if is_scalar_ty_kind(td.kind) || td.kind == TyKind.Enum { return true; }
        return td.kind == TyKind.Struct && td.sym_id >= 0 && struct_is_supported(db, td.sym_id, 0);
    }
    return is_supported_value_ty(db, td, 0);
}

fn is_mut_ref_param(td: TypeDesc) -> bool {
    if td.array_kind == ArrayKind.Fixed {
        return td.is_ref && !td.is_const;
    }
    if td.kind == TyKind.ByteBuf || td.kind == TyKind.Struct {
        return td.is_ref && !td.is_const;
    }
    if td.kind == TyKind.ByteSlice {
        return td.array_kind == ArrayKind.Slice && !td.is_ref && !td.is_const;
    }
    if td.kind == TyKind.Slice {
        if td.is_buf { return td.is_ref && !td.is_const; }
        return td.array_kind == ArrayKind.Slice && !td.is_ref && !td.is_const;
    }
    return td.is_ref && !td.is_const && (is_scalar_ty_kind(td.kind) || is_enum_or_variant_ty(td.kind));
}

fn push_unique_i32(arr: i32[>..]&, val: i32) {
    guard val >= 0 else { return; }
    for x in arr {
        if x == val { return; }
    }
    arr.push(val);
}

recursive fn record_used_type(db: const CompilerDb&, st: AnalysisState&, td: TypeDesc, depth: i32) {
    guard depth < 16 else { return; }
    if td.kind == TyKind.Slice {
        if is_enum_or_variant_ty(td.elem_kind) || td.elem_kind == TyKind.Struct {
            record_used_type(db, st, TypeDesc { kind: td.elem_kind, sym_id: td.sym_id, .. }, inc_i32(depth));
        }
        return;
    }
    if is_enum_or_variant_ty(td.kind) {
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
                    record_used_type(db, st, ftd, inc_i32(depth));
                }
                f = db.nodes[f].next;
            }
        }
        st.used_types.push(td.sym_id);
    }
}

// A reason is written after "unsupported " (the header, the diagnostics,
// `hiss check`): one given with the word drops it.
fn mark_skip(plan: FnPlan&, reason: const u8[:], sp: Span) {
    if plan.skipped { return; }
    plan.skipped = true;
    copy_bounded_str(plan.skip_reason, if slice_starts_with(reason, "unsupported ") { reason[12..] } else { reason });
    plan.skip_line = sp.line;
    plan.skip_col = sp.col;
}

// Appends `name` with each run of whitespace, line breaks too, as one space:
// a name quoted from source (a construct taken for a call, say) can span
// lines, and a reason is one line. False if it did not fit.
fn push_one_line(buf: u8[..256]&, name: const u8[:]) -> bool {
    var gap = false;
    for b in name {
        if b == ' ' || b == '\t' || b == '\n' || b == '\r' {
            gap = true;
            continue;
        }
        if gap && buf.len < buf.cap { buf.push(' '); }
        gap = false;
        if buf.len >= buf.cap { return false; }
        buf.push(b);
    }
    return true;
}

fn reason_push(buf: u8[..256]&, s: const u8[:]) {
    for b in s {
        if buf.len < buf.cap { buf.push(b); }
    }
}

// The struct whose field keeps a struct from translating, and that field:
// for `struct Outer { next: Inner? }`, Outer and `next`; inside the field's
// own struct if that is why (`struct A { b: B }`). -1, -1 if none.
recursive fn unsupported_struct_field(db: const CompilerDb&, sym_id: i32, depth: i32) -> i32, i32 {
    guard depth < 16 && sym_id >= 0 && sym_id < db.symbols.len else { return -1, -1; }
    let node_id = db.symbols[sym_id].decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return -1, -1; }
    var f = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl && (db.nodes[f].extra_flags & PARAM_FLAG_PAD_FIELD) == 0 {
            let ftd = parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
            if ftd.is_ref || !is_supported_value_ty(db, ftd, inc_i32(depth)) {
                let inner = if ftd.kind == TyKind.Struct || ftd.elem_kind == TyKind.Struct { ftd.sym_id } else { -1 };
                if !ftd.is_ref && inner >= 0 && inner != sym_id {
                    let s2, f2 = unsupported_struct_field(db, inner, inc_i32(depth));
                    if f2 >= 0 { return s2, f2; }
                }
                return sym_id, f;
            }
        }
        f = db.nodes[f].next;
    }
    return -1, -1;
}

// The name a type is of at its base, past `const`, `&`, `?`, parentheses
// and array suffixes: `Name` of `const Name&` and of `Name[4]`.
fn type_base_name(raw: const u8[:]) -> const u8[:] {
    var t = trim_ascii_ws(raw);
    for step in 16 {
        let no_ref, _ = strip_ref_suffix_v2(t);
        t = trim_ascii_ws(no_ref);
        if slice_ends_with(t, "?") && t.len > 1 { t = trim_ascii_ws(t[..dec_i64(t.len)]); continue; }
        if slice_starts_with(t, "const ") { t = trim_ascii_ws(t[6..]); continue; }
        if t.len >= 2 && t[0] == '(' && t[dec_i64(t.len)] == ')' { t = trim_ascii_ws(t[1..dec_i64(t.len)]); continue; }
        let lb = if slice_ends_with(t, "]") { find_outer_bracket(t) } else { -1 };
        if lb > 0 { t = trim_ascii_ws(t[..lb]); continue; }
        break;
    }
    return t;
}

// The type alias a type names at its base (type_base_name), or -1.
fn alias_named_in(db: const CompilerDb&, raw: const u8[:], file_id: i32) -> i32 {
    let sym = find_symbol_in_file(db, file_id, type_base_name(raw));
    return if sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.TypeAliasSym { sym } else { -1 };
}

// The name a type is of at its base when nothing declares it where it is
// written (a type of a module not loaded: `Tpm`, `asn1::Tlv`), or "".
fn unknown_type_named_in(db: const CompilerDb&, raw: const u8[:], file_id: i32) -> const u8[:] {
    let t = type_base_name(raw);
    guard is_const_name(t) && ty_kind_from_prim_name_v2(t) == TyKind.Unknown else { return ""; }
    return if find_symbol_in_file(db, file_id, t) < 0 { t } else { "" };
}

// Why a type alias does not resolve (alias_target_desc): what it names,
// "alias of an array type u8[..255]", "alias of u32 in nodes".
fn push_alias_reason(db: const CompilerDb&, asym: i32, buf: u8[..256]&) {
    let tsp = db.symbols[asym].type_span;
    let target = parse_type_desc(db, text_of(db, tsp), tsp.file_id);
    let is_array = target.array_kind != ArrayKind.None || is_slice_or_buf_ty(target.kind);
    reason_push(buf, if target.is_ref { "alias of a reference type " } else if is_array { "alias of an array type " } else { "alias of " });
    let _ = push_one_line(buf, trim_ascii_ws(text_of(db, tsp)));
}

// A skip reason for a type hiss does not translate: `what` and the type as
// written, and where a struct is why, the field and its type, which hiss
// otherwise drops without a word: "parameter type const Outer&: field
// Outer.next: Inner?"; where an alias is why, what it names.
fn type_reason(db: const CompilerDb&, what: const u8[:], raw_ty: const u8[:], file_id: i32, td: TypeDesc, buf: u8[..256]&) {
    buf.clear();
    reason_push(buf, what);
    reason_push(buf, " ");
    let _ = push_one_line(buf, trim_ascii_ws(raw_ty));
    let asym = if td.kind == TyKind.Unsupported { alias_named_in(db, raw_ty, file_id) } else { -1 };
    if asym >= 0 {
        reason_push(buf, ": ");
        push_alias_reason(db, asym, buf);
        return;
    }
    let unknown = if td.kind == TyKind.Unsupported { unknown_type_named_in(db, raw_ty, file_id) } else { "" };
    if unknown.len > 0 {
        reason_push(buf, ": unknown type ");
        reason_push(buf, unknown);
        return;
    }
    if td.kind == TyKind.Variant || td.elem_kind == TyKind.Variant {
        reason_push(buf, ": variant type");
        return;
    }
    let esym = if td.kind == TyKind.Enum || td.elem_kind == TyKind.Enum { td.sym_id } else { -1 };
    if esym >= 0 && !enum_is_supported(db, esym, 0) {
        let v, f = unsupported_enum_payload(db, esym);
        let en = db.symbols[esym].decl_node;
        if v >= 0 {
            reason_push(buf, ": ");
            push_variant_reason(db, esym, v, f, buf);
        } else if en >= 0 && en < db.nodes.len && db.nodes[en].first < 0 {
            reason_push(buf, ": enum without variants");
        }
        return;
    }
    let sym = if td.kind == TyKind.Struct || td.elem_kind == TyKind.Struct { td.sym_id } else { -1 };
    guard sym >= 0 && !struct_is_supported(db, sym, 0) else { return; }
    push_struct_drop(db, sym, buf);
}

// Why hiss does not declare a struct: ": field Outer.next: Inner?", the
// field whose type it does not translate, inside a nested struct if that is
// why (unsupported_struct_field).
fn push_struct_drop(db: const CompilerDb&, sym: i32, buf: u8[..256]&) {
    let s, f = unsupported_struct_field(db, sym, 0);
    guard f >= 0 else { return; }
    reason_push(buf, ": ");
    push_member_reason(db, "field ", s, f, buf);
}

// "field Opt.a: i64?" or "variant Shape.Circle: field r: Opt": a member
// of type `sym` (`f`), and the type it has, as written.
fn push_member_reason(db: const CompilerDb&, what: const u8[:], sym: i32, f: i32, buf: u8[..256]&) {
    reason_push(buf, what);
    reason_push(buf, strip_ns_prefix(trim_ascii_ws(text_of(db, db.symbols[sym].name_span))));
    reason_push(buf, ".");
    reason_push(buf, trim_ascii_ws(text_of(db, db.nodes[f].span)));
    reason_push(buf, ": ");
    let _ = push_one_line(buf, trim_ascii_ws(text_of(db, db.nodes[f].aux_span)));
}

// A declaration hiss leaves out of the module that is no function: the
// keyword declaring it (`struct`, `enum`, `type`, `const`, `let`, `var`),
// its name, why, and where. `hiss check` lists them after the functions,
// the module's header and the diagnostics after the skipped functions.
struct DeclSkip {
    kind:    u8[..8] = [],
    name:    Span,
    file_id: i32       = -1,
    reason:  u8[..256] = [],
    line:    i32       = 0,
    col:     i32       = 0,
}

// The variant and payload field that keep an enum from translating
// (enum_is_supported), or -1, -1.
fn unsupported_enum_payload(db: const CompilerDb&, sym: i32) -> i32, i32 {
    let node_id = db.symbols[sym].decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return -1, -1; }
    var v = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard v >= 0 && v < db.nodes.len else { break; }
        var pf = db.nodes[v].first;
        for ps in db.nodes.len {
            guard pf >= 0 && pf < db.nodes.len else { break; }
            if db.nodes[pf].kind == AstKind.FieldDecl {
                let ftd = parse_type_desc(db, text_of(db, db.nodes[pf].aux_span), db.nodes[pf].aux_span.file_id);
                if ftd.is_ref || !is_supported_value_ty(db, ftd, 1) { return v, pf; }
            }
            pf = db.nodes[pf].next;
        }
        v = db.nodes[v].next;
    }
    return -1, -1;
}

// "variant E.V: field v: i64?": the variant of enum `sym` and the payload
// field (unsupported_enum_payload) that keep it from translating.
fn push_variant_reason(db: const CompilerDb&, sym: i32, v: i32, f: i32, why: u8[..256]&) {
    reason_push(why, "variant ");
    reason_push(why, strip_ns_prefix(trim_ascii_ws(text_of(db, db.symbols[sym].name_span))));
    reason_push(why, ".");
    reason_push(why, trim_ascii_ws(text_of(db, db.nodes[v].span)));
    reason_push(why, ": field ");
    reason_push(why, trim_ascii_ws(text_of(db, db.nodes[f].span)));
    reason_push(why, ": ");
    let _ = push_one_line(why, trim_ascii_ws(text_of(db, db.nodes[f].aux_span)));
}

// The first field of a struct whose type keeps it from translating, where
// a report of the struct points; -1 if none.
fn own_unsupported_field(db: const CompilerDb&, sym: i32) -> i32 {
    let node_id = db.symbols[sym].decl_node;
    var f = if node_id >= 0 && node_id < db.nodes.len { db.nodes[node_id].first } else { -1 };
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl && (db.nodes[f].extra_flags & PARAM_FLAG_PAD_FIELD) == 0 {
            let ftd = parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
            if ftd.is_ref || !is_supported_value_ty(db, ftd, 1) { return f; }
        }
        f = db.nodes[f].next;
    }
    return -1;
}

fn push_decl_skip(db: const CompilerDb&, kind: const u8[:], decl: i32, at: i32, reason: const u8[:], out: DeclSkip[>..]&) {
    let where = if at >= 0 && at < db.nodes.len { db.nodes[at].span } else { db.nodes[decl].span };
    var d = DeclSkip { name: db.nodes[decl].span, file_id: db.nodes[decl].span.file_id, line: where.line, col: where.col, .. };
    copy_bounded_str(d.kind, kind);
    copy_bounded_str(d.reason, reason);
    out.push(d);
}

// Why hiss leaves out a struct, an enum or a type alias, and the node that
// is about; false if it declares it.
fn type_decl_problem(db: const CompilerDb&, decl: i32, why: u8[..256]&) -> bool, i32 {
    why.clear();
    let k = db.nodes[decl].kind;
    let sym = db.nodes[decl].ref_sym;
    guard sym >= 0 && sym < db.symbols.len else { reason_push(why, "declaration hiss does not resolve"); return true, -1; }
    if (k == AstKind.StructDecl || k == AstKind.EnumDecl) && db.nodes[decl].gen_count > 0 {
        reason_push(why, if k == AstKind.StructDecl { "generic struct" } else { "generic enum" });
        return true, -1;
    }
    if k == AstKind.StructDecl {
        guard !struct_is_supported(db, sym, 0) else { return false, -1; }
        let s, f = unsupported_struct_field(db, sym, 0);
        if f >= 0 { push_member_reason(db, "field ", s, f, why); }
        else { reason_push(why, "struct hiss does not translate"); }
        return true, own_unsupported_field(db, sym);
    }
    if k == AstKind.EnumDecl {
        guard !enum_is_supported(db, sym, 0) else { return false, -1; }
        let v, f = unsupported_enum_payload(db, sym);
        guard v >= 0 else { reason_push(why, if db.nodes[decl].first < 0 { "enum without variants" } else { "enum hiss does not translate" }); return true, -1; }
        push_variant_reason(db, sym, v, f, why);
        return true, f;
    }
    guard k == AstKind.TypeAlias && !alias_is_declared(db, sym) else { return false, -1; }
    let tsp = db.symbols[sym].type_span;
    type_reason(db, "aliased type", text_of(db, tsp), tsp.file_id, parse_type_desc(db, text_of(db, tsp), tsp.file_id), why);
    return true, -1;
}

// Every declaration of the files translated that hiss leaves out of the
// module, besides functions: structs and enums it does not translate (the
// field or variant why), type aliases of a type it does not, constants it
// cannot declare (const_problem), global variables. Under --fn none: the
// module holds what the selected functions use, and those that use one of
// these are skipped, naming it.
fn collect_decl_skips(db: const CompilerDb&, st: const AnalysisState&, out: DeclSkip[>..]&) {
    out.clear();
    guard !st.fn_filtered else { return; }
    var why:   u8[..256] = [];
    var stack: i32[..32] = [];
    for fi in db.files.len {
        guard db.files[fi].is_target else { continue; }
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            let k = db.nodes[cur].kind;
            let sym = db.nodes[cur].ref_sym;
            if k == AstKind.StructDecl || k == AstKind.EnumDecl || k == AstKind.TypeAlias {
                let bad, at = type_decl_problem(db, cur, why);
                let kw = if k == AstKind.StructDecl { "struct" } else if k == AstKind.EnumDecl { "enum" } else { "type" };
                if bad { push_decl_skip(db, kw, cur, at, why[..], out); }
            } else if (k == AstKind.ConstDecl || k == AstKind.LetDecl) && sym >= 0 && sym < db.symbols.len && !const_is_declared(db, sym) {
                stack.clear();
                let _, at = const_problem(db, sym, st.debug_mode, stack, why);
                let kw = if db.symbols[sym].is_var { "var" } else if k == AstKind.ConstDecl { "const" } else { "let" };
                push_decl_skip(db, kw, cur, at, why[..], out);
            }
            cur = db.nodes[cur].next;
        }
    }
}

// Whether a name quoted from source is a name: `a`, `ns::a`, `T.v`. Not
// text hiss took for one, such as `par for i in xs` or a block argument.
fn is_name_text(s: const u8[:]) -> bool {
    guard s.len > 0 else { return false; }
    for b in s {
        let ok = (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_' || b == ':' || b == '.';
        if !ok { return false; }
    }
    return true;
}

fn mark_skip_callee(plan: FnPlan&, prefix: const u8[:], name: const u8[:], sp: Span) {
    if plan.skipped { return; }
    var buf: u8[..256] = [];
    copy_bounded_str(buf, prefix);
    if !push_one_line(buf, name) && buf.len >= 3 {
        buf[sub_i64(buf.len, 3)] = '.';
        buf[sub_i64(buf.len, 2)] = '.';
        buf[sub_i64(buf.len, 1)] = '.';
    }
    plan.skipped = true;
    copy_bounded_str(plan.skip_reason, buf[..]);
    plan.skip_line = sp.line;
    plan.skip_col = sp.col;
}

fn str_in_list(list: const u8[..64][>..]&, s: const u8[:]) -> bool {
    for item in list {
        if item[..] == s { return true; }
    }
    return false;
}

fn push_unique_name64(list: u8[..64][>..]&, s: const u8[:]) {
    if s.len == 0 || str_in_list(list, s) { return; }
    var b: u8[..64] = [];
    copy_bounded_str(b, s);
    list.push(b);
}

fn collect_param_slice_provenance(
    db:        const CompilerDb&,
    fn_node:   i32,
    mut_bufs:  u8[..64][>..]&,
    safe_srcs: u8[..64][>..]&,
) {
    var child = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            let td = parse_type_desc(db, text_of(db, db.nodes[child].aux_span), db.nodes[child].aux_span.file_id);
            let pn = trim_ascii_ws(text_of(db, db.nodes[child].span));
            if td.kind == TyKind.ByteBuf && td.is_ref && !td.is_const {
                push_unique_name64(mut_bufs, pn);
            } else if (td.kind == TyKind.ByteSlice || td.kind == TyKind.Slice) && td.is_const && !td.is_buf {
                push_unique_name64(safe_srcs, pn);
            }
        }
        child = db.nodes[child].next;
    }
}

recursive fn expr_traces_to_safe_src(
    db:        const CompilerDb&,
    node_id:   i32,
    safe_srcs: const u8[..64][>..]&,
    mut_bufs:  const u8[..64][>..]&,
) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.StringLit { return true; }
    if k == AstKind.Ident {
        let nm = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
        if str_in_list(mut_bufs, nm) { return false; }
        return str_in_list(safe_srcs, nm);
    }
    if k == AstKind.SliceExpr {
        return expr_traces_to_safe_src(db, db.nodes[node_id].first, safe_srcs, mut_bufs);
    }
    if k == AstKind.CallExpr {
        let callee = find_fn_decl_in_file_argc(db, db.nodes[node_id].span.file_id, trim_ascii_ws(text_of(db, db.nodes[node_id].span)), count_call_args(db, node_id));
        if callee >= 0 {
            var arg = db.nodes[node_id].first;
            var any_safe = false;
            for step in db.nodes.len {
                guard arg >= 0 && arg < db.nodes.len else { break; }
                let tk = db.nodes[arg].ty_kind;
                if tk == TyKind.ByteSlice || tk == TyKind.Slice {
                    if !expr_traces_to_safe_src(db, arg, safe_srcs, mut_bufs) { return false; }
                    any_safe = true;
                }
                arg = db.nodes[arg].next;
            }
            return any_safe;
        }
    }
    return false;
}

fn slice_ret_avoids_mut_bufs(db: const CompilerDb&, fn_node: i32) -> bool {
    var mut_bufs:  u8[..64][>..] = [];
    var safe_srcs: u8[..64][>..] = [];
    collect_param_slice_provenance(db, fn_node, mut_bufs, safe_srcs);
    if mut_bufs.len == 0 { return true; }
    if safe_srcs.len == 0 { return false; }
    var body: i32 = -1;
    var ch = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard ch >= 0 && ch < db.nodes.len else { break; }
        if db.nodes[ch].kind == AstKind.Block { body = ch; }
        ch = db.nodes[ch].next;
    }
    guard body >= 0 else { return false; }
    var cur = body;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        if k == AstKind.LetDecl && db.nodes[cur].first >= 0 {
            let rhs = db.nodes[cur].first;
            if expr_traces_to_safe_src(db, rhs, safe_srcs, mut_bufs) {
                let lhs = trim_ascii_ws(text_of(db, db.nodes[cur].span));
                if slice_find(lhs, ",") < 0 {
                    push_unique_name64(safe_srcs, lhs);
                } else {
                    let p0, _, _ = split_at_str(lhs, ",");
                    push_unique_name64(safe_srcs, trim_ascii_ws(p0));
                }
            }
        } else if k == AstKind.AssignStmt {
            let lhs = trim_ascii_ws(text_of(db, db.nodes[cur].span));
            let rhs = db.nodes[cur].first;
            if (db.nodes[cur].flags & ASSIGN_FLAG_MULTI) != 0 || slice_find(lhs, ",") >= 0 {
                if lhs.len > 0 {
                    let p0, _, _ = split_at_str(lhs, ",");
                    if str_in_list(safe_srcs, trim_ascii_ws(p0)) && rhs >= 0
                        && !expr_traces_to_safe_src(db, rhs, safe_srcs, mut_bufs) {
                        return false;
                    }
                }
            } else if str_in_list(safe_srcs, lhs) && rhs >= 0
                && !expr_traces_to_safe_src(db, rhs, safe_srcs, mut_bufs) {
                return false;
            }
        } else if k == AstKind.ReturnStmt {
            let r0 = db.nodes[cur].first;
            if r0 >= 0 && !expr_traces_to_safe_src(db, r0, safe_srcs, mut_bufs) {
                return false;
            }
        }
        cur = advance_preorder(db, body, cur);
    }
    return true;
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
    for step in inc_i64(raw.len) {
        let part, tail, has_comma = split_top_type_comma(rest);
        let td = parse_type_desc(db, part, ret_sp.file_id);
        if is_float_ty(td.kind) || is_float_ty(td.elem_kind) { plan.has_float = true; }
        var why: u8[..256] = [];
        type_reason(db, "return type", part, ret_sp.file_id, td, why);
        // A reference result is not translated. A growable array result
        // (`u8[>..]`, `u8[>..<]`, `T[>..]`), alone or among several, is: a
        // value the caller owns, built in its destination, a returned local
        // moved, storage reaching it only through `copy` (goose_spec.md
        // §4.1, §7.3). Nothing aliases it, so it is the `Array` a builder
        // is, with nothing to write back.
        if td.is_ref {
            mark_skip(plan, why[..], ret_sp);
            return false;
        }
        if (td.kind == TyKind.ByteSlice || td.kind == TyKind.Slice) && td.array_kind == ArrayKind.Slice {
            if !td.is_const {
                mark_skip(plan, why[..], ret_sp);
                return false;
            }
            if has_mut_byte_buf && !slice_ret_avoids_mut_bufs(db, plan.fn_node) {
                mark_skip(plan, "slice return with mutable buffer param", ret_sp);
                return false;
            }
        }
        if !is_supported_value_ty(db, td, 0) {
            mark_skip(plan, why[..], ret_sp);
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

// An `extern fn` (goose_spec.md §7.10): a C function, which hiss declares
// opaque, its type without a body (emit/lean.goose write_extern_decl).
fn is_extern_fn(db: const CompilerDb&, fn_node: i32) -> bool {
    return (db.nodes[fn_node].flags & FN_FLAG_EXTERN) != 0 || (db.nodes[fn_node].mod_flags & FN_MOD_EXTERN) != 0;
}

// `extern pure fn`: no effects, so equal arguments give equal results.
fn is_pure_extern_fn(db: const CompilerDb&, fn_node: i32) -> bool {
    return is_extern_fn(db, fn_node) && (db.nodes[fn_node].mod_flags & FN_MOD_PURE) != 0;
}

// The C symbol of an extern fn: the string after `=` (or, deprecated,
// after `extern`), else its Goose leaf name (goose_spec.md §7.10).
fn extern_c_symbol(db: const CompilerDb&, fn_node: i32) -> const u8[:] {
    let sym_n = db.nodes[fn_node].ext_sym_node;
    if sym_n >= 0 && sym_n < db.nodes.len { return text_of(db, db.nodes[sym_n].span); }
    return strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[fn_node].span)));
}

let EXTERN_EFFECTS_REASON = "extern fn with effects (use --io)";

// An extern fn has no body to check. One whose calls hiss writes as a
// Hiss builtin (min, popcount, ...) is not declared. `extern pure fn`
// promises no effects. Any other extern may have some, an abort or a crash
// in C among them: with --io it is an IO action that may abort, and its
// callers are IO too (propagate_one_round); without --io it is skipped.
fn check_extern_header(db: const CompilerDb&, plan: FnPlan&, allow_io: bool) -> bool {
    let sp = db.nodes[plan.fn_node].span;
    if is_scalar_builtin_name(trim_ascii_ws(text_of(db, sp))) {
        plan.selected = false;
        plan.builtin_extern = true;
        return false;
    }
    if is_pure_extern_fn(db, plan.fn_node) { return true; }
    guard allow_io else {
        mark_skip(plan, EXTERN_EFFECTS_REASON, sp);
        return false;
    }
    plan.may_abort = true;
    plan.uses_io = true;
    return true;
}

fn check_fn_header(db: const CompilerDb&, plan: FnPlan&, allow_io: bool) -> bool {
    let flags = db.nodes[plan.fn_node].flags;
    let mflags = db.nodes[plan.fn_node].mod_flags;
    let sp = db.nodes[plan.fn_node].span;
    if is_extern_fn(db, plan.fn_node) && !check_extern_header(db, plan, allow_io) {
        return false;
    }
    if (flags & FN_FLAG_GENERIC) != 0 || (mflags & FN_MOD_GENERIC) != 0 {
        mark_skip(plan, "generic fn", sp);
        return false;
    }
    // A coroutine's body yields (goose_spec.md §7.16); written as a function,
    // it lost its `yield`s.
    if (mflags & FN_MOD_CORO) != 0 {
        mark_skip(plan, "coro fn", sp);
        return false;
    }
    if (flags & FN_FLAG_RECURSIVE) != 0 || (mflags & FN_MOD_RECURSIVE) != 0 {
        plan.is_recursive = true;
    }
    if (mflags & FN_MOD_INLINE) != 0 { plan.is_inline = true; }
    if (mflags & FN_MOD_SIMD) != 0 { plan.is_simd = true; }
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
            if is_float_ty(td.kind) || is_float_ty(td.elem_kind) { plan.has_float = true; }
            if !is_supported_param_ty(db, td) {
                var why: u8[..256] = [];
                type_reason(db, "parameter type", ty_text, db.nodes[child].aux_span.file_id, td, why);
                mark_skip(plan, why[..], db.nodes[child].span);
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

fn effective_fn_ns(db: const CompilerDb&, fn_node: i32, file_id: i32) -> const u8[:] {
    let decl_ns = trim_ascii_ws(text_of(db, db.nodes[fn_node].decl_ns_span));
    if decl_ns.len > 0 { return decl_ns; }
    if (db.nodes[fn_node].extra_flags & IDENT_FLAG_GLOBAL_QUAL) != 0 { return ""; }
    if file_id >= 0 && file_id < db.files.len {
        return trim_ascii_ws(text_of(db, db.files[file_id].ns_span));
    }
    return "";
}

fn find_plan_by_name(db: const CompilerDb&, st: const AnalysisState&, name: const u8[:]) -> i32 {
    let has_ns = slice_find(name, "::") >= 0;
    let bare = strip_ns_prefix(name);
    var first_leaf: i32 = -1;
    for i in st.plans.len {
        let p_node = st.plans[i].fn_node;
        let pname = trim_ascii_ws(text_of(db, db.nodes[p_node].span));
        if has_ns {
            let pns = effective_fn_ns(db, p_node, st.plans[i].file_id);
            let want_ns = trim_ascii_ws(name[..slice_find(name, "::")]);
            if pns == want_ns && pname == bare {
                return i as i32;
            }
        } else if pname == name {
            if first_leaf < 0 { first_leaf = i as i32; }
            if effective_fn_ns(db, p_node, st.plans[i].file_id).len == 0 {
                return i as i32;
            }
        }
    }
    return if has_ns { -1 } else { first_leaf };
}

fn plan_param_sig_matches_call(db: const CompilerDb&, fn_node: i32, call_node: i32) -> bool {
    return plan_param_sig_score(db, fn_node, call_node) > 0;
}

fn record_ovl_candidate(
    score:     i32,
    idx:       i32,
    exact_m:   i32&,
    exact_amb: bool&,
    widen_m:   i32&,
    widen_amb: bool&,
) {
    if score == 2 {
        if exact_m >= 0 { exact_amb = true; }
        exact_m = idx;
    } else if score == 1 {
        if widen_m >= 0 { widen_amb = true; }
        widen_m = idx;
    }
}

fn find_plan_by_node(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> i32 {
    guard node_id >= 0 && node_id < db.nodes.len else { return -1; }
    let sym = db.nodes[node_id].ref_sym;
    if sym >= 0 && sym < st.sym_to_plan.len {
        let pidx = st.sym_to_plan[sym];
        if pidx >= 0 && pidx < st.plans.len {
            let p_node = st.plans[pidx].fn_node;
            if fn_accepts_argc(db, p_node, count_call_args(db, node_id)) && !st.plans[pidx].mangle_types {
                return pidx;
            }
        }
    }
    let raw_name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let fid = db.nodes[node_id].span.file_id;
    var resolved: u8[>..] = [];
    let name = if resolve_ns_alias_dyn(db, fid, raw_name, resolved) { resolved[..] } else { raw_name };
    let argc = count_call_args(db, node_id);
    let has_ns = slice_find(name, "::") >= 0;
    let bare = strip_ns_prefix(name);
    let want_ns = if has_ns {
        trim_ascii_ws(name[..slice_find(name, "::")])
    } else if fid >= 0 && fid < db.files.len {
        trim_ascii_ws(text_of(db, db.files[fid].ns_span))
    } else {
        ""
    };
    var ns_arity_match:  i32 = -1;
    var any_arity_match: i32 = -1;
    // Same-arity overloads (mangle_types): exact match beats widening/decay;
    // if tied or unmatched, return -1 rather than picking arbitrarily.
    var ovl_seen:      bool = false;
    var exact_match:   i32  = -1;
    var exact_amb:     bool = false;
    var widen_match:   i32  = -1;
    var widen_amb:     bool = false;
    var any_ovl_seen:  bool = false;
    var any_exact_m:   i32  = -1;
    var any_exact_amb: bool = false;
    var any_widen_m:   i32  = -1;
    var any_widen_amb: bool = false;
    for i in st.plans.len {
        let p_node = st.plans[i].fn_node;
        let pname = trim_ascii_ws(text_of(db, db.nodes[p_node].span));
        guard pname == bare && fn_accepts_argc(db, p_node, argc) else { continue; }
        let pns = effective_fn_ns(db, p_node, st.plans[i].file_id);
        let same_ns = if has_ns { pns == want_ns } else { pns == want_ns || pns.len == 0 };
        if same_ns {
            if st.plans[i].mangle_types {
                ovl_seen = true;
                record_ovl_candidate(plan_param_sig_score(db, p_node, node_id), i as i32, exact_match, exact_amb, widen_match, widen_amb);
                continue;
            }
            if plan_param_sig_matches_call(db, p_node, node_id) { return i as i32; }
            if ns_arity_match < 0 || pns == want_ns { ns_arity_match = i as i32; }
        } else if !has_ns {
            if st.plans[i].mangle_types {
                any_ovl_seen = true;
                record_ovl_candidate(plan_param_sig_score(db, p_node, node_id), i as i32, any_exact_m, any_exact_amb, any_widen_m, any_widen_amb);
            } else if any_arity_match < 0 {
                any_arity_match = i as i32;
            }
        }
    }
    if ovl_seen {
        if exact_match >= 0 { return if exact_amb { -1 } else { exact_match }; }
        return if widen_amb { -1 } else { widen_match };
    }
    if ns_arity_match >= 0 { return ns_arity_match; }
    if has_ns { return -1; }
    if any_ovl_seen {
        if any_exact_m >= 0 { return if any_exact_amb { -1 } else { any_exact_m }; }
        return if any_widen_amb { -1 } else { any_widen_m };
    }
    if any_arity_match >= 0 { return any_arity_match; }
    return find_plan_by_name(db, st, name);
}

fn is_supported_bin_op(op: u8) -> bool {
    if op == TOK_PLUS || op == TOK_MINUS || op == TOK_MUL || op == TOK_DIV || op == TOK_MOD {
        return true;
    }
    if op == TOK_EQ || op == TOK_NE || op == TOK_LT || op == TOK_LE || op == TOK_GT || op == TOK_GE {
        return true;
    }
    if op == TOK_REF_EQ || op == TOK_REF_NE { return true; }
    if op == TOK_ANDAND || op == TOK_OROR { return true; }
    if op == TOK_AMP || op == TOK_PIPE || op == TOK_CARET { return true; }
    return op == TOK_SHL || op == TOK_SHR;
}

fn is_debug_checked_bin(op: u8, ty: TyKind) -> bool {
    if !is_signed_ty(ty) { return false; }
    return op == TOK_PLUS || op == TOK_MINUS || op == TOK_MUL || op == TOK_DIV;
}

fn is_extra_pure_builtin(name: const u8[:]) -> bool {
    let base = strip_ns_prefix(name);
    if base == "abs" || base == "clamp" || base == "copy" || base == "default" { return true; }
    if base == "div_euclid" || base == "rem" || base == "abort" || base == "panic" || base == "exit" { return true; }
    return false;
}

// The builtins hiss lean --io translates (and plain hiss lean skips):
// print and exit, which need `IO`, and format and str, which render values
// as print does into bytes.
fn is_io_builtin(name: const u8[:]) -> bool {
    let base = strip_ns_prefix(name);
    return base == "print" || base == "format" || base == "str" || base == "exit";
}

fn io_builtin_needs_io(name: const u8[:]) -> bool {
    let base = strip_ns_prefix(name);
    return base == "print" || base == "exit";
}

// Whether print, format and str render a value as Goose does: a byte string
// as its bytes, an integer or a bool through Lean's toString, which writes
// them as Goose does. Not a value of a type Goose writes otherwise: a float
// (Goose writes the shortest decimal that reads back, `0.1`; toString
// another), an array of another element (`[1, 2]`, not `#[1, 2]`), a
// struct, an enum, an optional; nor one whose type the sema did not infer,
// which toString would write as whatever it is.
fn is_rendered_arg(db: const CompilerDb&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    if k == AstKind.StringLit || k == AstKind.CharLit || k == AstKind.IntLit || k == AstKind.BoolLit { return true; }
    let tk = db.nodes[node_id].ty_kind;
    return tk == TyKind.ByteSlice || tk == TyKind.ByteBuf || tk == TyKind.Bool || is_int_or_lit(tk);
}

// Why hiss lean --io cannot translate a call of an I/O builtin, or "": an
// argument it does not render, format into something other than a growable
// byte buffer variable or field, exit without one integer.
fn io_builtin_call_problem(db: const CompilerDb&, node_id: i32) -> const u8[:], i32 {
    let base = strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[node_id].span)));
    var a = db.nodes[node_id].first;
    if base == "exit" {
        let ok = a >= 0 && db.nodes[a].next < 0
            && (is_int_ty(db.nodes[a].ty_kind) || db.nodes[a].ty_kind == TyKind.IntLit || db.nodes[a].kind == AstKind.IntLit);
        return if ok { "" } else { "io builtin exit without one integer code" }, node_id;
    }
    if base == "format" {
        var root = a;
        for step in db.nodes.len {
            guard root >= 0 && db.nodes[root].kind == AstKind.FieldExpr else { break; }
            root = db.nodes[root].first;
        }
        let grows = a >= 0 && db.nodes[a].ty_kind == TyKind.ByteBuf
            && (db.nodes[a].array_kind == ArrayKind.Grow || db.nodes[a].array_kind == ArrayKind.GrowShrink);
        guard root >= 0 && db.nodes[root].kind == AstKind.Ident && grows else {
            return "io builtin format into a value that is not a growable byte buffer", node_id;
        }
        a = db.nodes[a].next;
    }
    for step in db.nodes.len {
        guard a >= 0 && a < db.nodes.len else { break; }
        if !is_rendered_arg(db, a) {
            let unknown = db.nodes[a].ty_kind == TyKind.Unknown || db.nodes[a].ty_kind == TyKind.Unsupported;
            return if unknown { "io builtin argument of a type hiss does not infer: " } else { "io builtin argument hiss does not render as Goose does: " }, a;
        }
        a = db.nodes[a].next;
    }
    return "", -1;
}

fn check_minmax_builtin(db: const CompilerDb&, node_id: i32) -> bool {
    let a0 = db.nodes[node_id].first;
    let a1 = if a0 >= 0 { db.nodes[a0].next } else { -1 };
    guard a0 >= 0 && a1 >= 0 else { return false; }
    let t0 = db.nodes[a0].ty_kind;
    let t1 = db.nodes[a1].ty_kind;
    return (is_int_or_lit(t0) || is_float_ty(t0)) && (is_int_or_lit(t1) || is_float_ty(t1))
        && unify_num_ty(t0, t1) != TyKind.Unknown;
}

fn check_unary_builtin(db: const CompilerDb&, node_id: i32, name: const u8[:], base: const u8[:]) -> bool {
    if base == "copy" { return true; }
    let a0 = db.nodes[node_id].first;
    let t0 = if a0 >= 0 { db.nodes[a0].ty_kind } else { TyKind.Unknown };
    if is_bit_builtin(name) {
        return t0 == TyKind.IntLit || (is_int_ty(t0) && !is_signed_ty(t0));
    }
    if is_ct_barrier_builtin(name) {
        let want = if base == "ct_barrier_u8" { TyKind.U8 } else if base == "ct_barrier_u32" { TyKind.U32 } else { TyKind.U64 };
        return t0 == TyKind.IntLit || t0 == want;
    }
    return false;
}

fn check_binary_builtin(db: const CompilerDb&, node_id: i32, name: const u8[:], base: const u8[:]) -> bool {
    if base == "div_euclid" || base == "rem" { return true; }
    let a0 = db.nodes[node_id].first;
    let a1 = if a0 >= 0 { db.nodes[a0].next } else { -1 };
    guard a0 >= 0 && a1 >= 0 else { return false; }
    if is_minmax_builtin(name) { return check_minmax_builtin(db, node_id); }
    if is_mulhi_u64_builtin(name) {
        return is_int_or_lit(db.nodes[a0].ty_kind) && is_int_or_lit(db.nodes[a1].ty_kind);
    }
    if is_read_u64le_builtin(name) {
        let bt = db.nodes[a0].ty_kind;
        return (bt == TyKind.ByteSlice || bt == TyKind.ByteBuf) && is_int_or_lit(db.nodes[a1].ty_kind);
    }
    return false;
}

fn check_scalar_builtin_call(db: const CompilerDb&, node_id: i32) -> bool {
    guard db.nodes[node_id].kind == AstKind.CallExpr else { return false; }
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let base = strip_ns_prefix(name);
    let argc = count_call_args(db, node_id);
    if (base == "abort" || base == "panic" || base == "exit") && argc <= 1 { return true; }
    if base == "default" && argc == 0 {
        let dt = db.nodes[node_id].ty_kind;
        return dt != TyKind.Unknown && dt != TyKind.Unsupported;
    }
    if argc == 1 { return check_unary_builtin(db, node_id, name, base); }
    if argc == 2 { return check_binary_builtin(db, node_id, name, base); }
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

// Whether a subtree reads or writes `name`: an identifier, or the target of
// an assignment (`c.r = 1`), which the parser keeps as text.
recursive fn subtree_uses_name(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    let txt = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    if k == AstKind.Ident && txt == name { return true; }
    if k == AstKind.AssignStmt && slice_starts_with(txt, name) {
        let rest = txt[name.len..];
        if rest.len == 0 || rest[0] == '.' || rest[0] == '[' || rest[0] == ' ' || rest[0] == ',' { return true; }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_uses_name(db, child, name) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// A match binder (`Circle c =>`) holds a value of the variant type
// (goose_spec.md §8.1), which Lean has no type for: an arm that uses it skips
// the function; the emitter writes one that does not as `Shape.Circle ..`.
fn check_arm_binder(db: const CompilerDb&, plan: FnPlan&, arm: i32) -> bool {
    guard db.nodes[arm].extra_count > 0 else { return true; }
    let pat = db.nodes[arm].extra_start;
    guard pat >= 0 && pat < db.nodes.len && db.nodes[pat].kind == AstKind.PatVariant else { return true; }
    let bsp = db.nodes[pat].aux_span;
    let bname = trim_ascii_ws(text_of(db, bsp));
    guard bname.len > 0 && subtree_uses_name(db, db.nodes[arm].first, bname) else { return true; }
    mark_skip_callee(plan, "variant payload binder ", bname, bsp);
    return false;
}

fn collect_body_slice_aliases(db: const CompilerDb&, fn_node: i32, mut_name: const u8[:], aliases: u8[..64][>..]&) {
    push_unique_name64(aliases, mut_name);
    var cur = fn_node;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.LetDecl && db.nodes[cur].first >= 0 {
            let rhs = db.nodes[cur].first;
            if db.nodes[rhs].kind == AstKind.SliceExpr {
                for a in aliases {
                    if subtree_mentions_ident(db, db.nodes[rhs].first, a[..]) {
                        push_unique_name64(aliases, trim_ascii_ws(text_of(db, db.nodes[cur].span)));
                        break;
                    }
                }
            }
        }
        cur = advance_preorder(db, fn_node, cur);
    }
}

fn check_one_mut_ref_alias(
    db:     const CompilerDb&,
    plan:   FnPlan&,
    fn_n:   i32,
    call_n: i32,
    i_idx:  i32,
    name:   const u8[:],
) -> bool {
    var aliases: u8[..64][>..] = [];
    collect_body_slice_aliases(db, plan.fn_node, name, aliases);
    var p2 = db.nodes[fn_n].first;
    var a2 = db.nodes[call_n].first;
    for j in db.nodes.len {
        guard p2 >= 0 && a2 >= 0 && db.nodes[p2].kind == AstKind.ParamDecl else { break; }
        if j != i_idx {
            let p2td = parse_type_desc(db, text_of(db, db.nodes[p2].aux_span), db.nodes[p2].aux_span.file_id);
            if is_alias_sensitive_param(p2td) {
                for al in aliases {
                    if subtree_mentions_ident(db, a2, al[..]) {
                        mark_skip(plan, "aliased mutable ref argument", db.nodes[a2].span);
                        return false;
                    }
                }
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

fn recv_is_bounded_buf(db: const CompilerDb&, plan_fn: i32, recv: i32) -> bool {
    guard recv >= 0 && recv < db.nodes.len else { return false; }
    // A field or element: the type the type checker recorded on it.
    guard db.nodes[recv].kind == AstKind.Ident else { return is_bounded_arr_kind(db.nodes[recv].array_kind); }
    let rname = trim_ascii_ws(text_of(db, db.nodes[recv].span));
    var cur = plan_fn;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        if (k == AstKind.ParamDecl || k == AstKind.LetDecl) && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == rname {
            let td = parse_type_desc(db, text_of(db, db.nodes[cur].aux_span), db.nodes[cur].aux_span.file_id);
            return is_bounded_arr_kind(td.array_kind);
        }
        cur = advance_preorder(db, plan_fn, cur);
    }
    return false;
}

// The capacity of a bounded buffer the receiver names, `T[..N]`: N; -1
// for `T[..]`, whose capacity the type does not give, and for a receiver
// that is not a bounded buffer (recv_is_bounded_buf tells which).
fn bounded_buf_cap(db: const CompilerDb&, plan_fn: i32, recv: i32) -> i32 {
    guard recv >= 0 && recv < db.nodes.len else { return -1; }
    guard db.nodes[recv].kind == AstKind.Ident else {
        return if db.nodes[recv].array_kind == ArrayKind.StaticCap { db.nodes[recv].arr_len } else { -1 };
    }
    let rname = trim_ascii_ws(text_of(db, db.nodes[recv].span));
    var cur = plan_fn;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        if (k == AstKind.ParamDecl || k == AstKind.LetDecl) && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == rname {
            let td = parse_type_desc(db, text_of(db, db.nodes[cur].aux_span), db.nodes[cur].aux_span.file_id);
            return if td.array_kind == ArrayKind.StaticCap { td.static_len } else { -1 };
        }
        cur = advance_preorder(db, plan_fn, cur);
    }
    return -1;
}

fn recv_is_const_buf(db: const CompilerDb&, plan_fn: i32, recv: i32) -> bool {
    guard recv >= 0 && recv < db.nodes.len && db.nodes[recv].kind == AstKind.Ident else { return false; }
    let rname = trim_ascii_ws(text_of(db, db.nodes[recv].span));
    var cur = plan_fn;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        if (k == AstKind.ParamDecl || k == AstKind.LetDecl) && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == rname {
            let td = parse_type_desc(db, text_of(db, db.nodes[cur].aux_span), db.nodes[cur].aux_span.file_id);
            return td.is_const;
        }
        cur = advance_preorder(db, plan_fn, cur);
    }
    return false;
}

fn check_buf_ufcs_node(db: const CompilerDb&, plan: FnPlan&, node_id: i32, name: const u8[:]) -> bool {
    let recv = db.nodes[node_id].first;
    let is_buf_recv = recv >= 0
        && (db.nodes[recv].ty_kind == TyKind.ByteBuf || (db.nodes[recv].flags & IDENT_FLAG_BUF) != 0);
    let is_move = name == "move_from" && recv >= 0 && is_slice_or_buf_ty(db.nodes[recv].ty_kind);
    guard is_buf_recv || is_move else { return false; }
    let sp = db.nodes[node_id].span;
    // Into a slice (`a[..].move_from(b)`, a `u8[:]` parameter) the copy
    // would have to reach the array the slice views, which hiss does not
    // model; the emitter writes `move_from` into a buffer variable only.
    if is_move && !is_buf_recv {
        mark_skip(plan, "move_from into a slice", sp);
        return true;
    }
    if recv_is_const_buf(db, plan.fn_node, recv) {
        mark_skip(plan, "mutating method on const buffer", sp);
        return true;
    }
    let arg0 = db.nodes[recv].next;
    let arg1 = if arg0 >= 0 { db.nodes[arg0].next } else { -1 };
    let argc = sub_i32(count_call_args(db, node_id), 1);
    if (name == "push" || name == "append" || name == "pop_n" || name == "move_from") && argc != 1 {
        mark_skip(plan, "invalid buffer method arity", sp);
        return true;
    }
    if (name == "pop" || name == "clear") && argc != 0 {
        mark_skip(plan, "invalid buffer method arity", sp);
        return true;
    }
    if name == "resize" && (argc != 1 && argc != 2) {
        mark_skip(plan, "invalid buffer method arity", sp);
        return true;
    }
    if name == "append" && arg0 >= 0 && db.nodes[recv].kind == AstKind.Ident && db.nodes[arg0].kind == AstKind.Ident {
        if trim_ascii_ws(text_of(db, db.nodes[recv].span)) == trim_ascii_ws(text_of(db, db.nodes[arg0].span)) {
            mark_skip(plan, "self-aliasing append", sp);
            return true;
        }
    }
    if name == "pop" || name == "pop_n" || name == "resize" || name == "move_from" {
        plan.may_abort = true;
    }
    if (name == "push" || name == "append" || (name == "resize" && arg1 >= 0)) && recv_is_bounded_buf(db, plan.fn_node, recv) {
        // Growth past the capacity aborts: checked against it, which a
        // `T[..]` receiver does not give.
        if bounded_buf_cap(db, plan.fn_node, recv) < 0 {
            mark_skip(plan, "growing a bounded buffer of unknown capacity", sp);
            return true;
        }
        plan.may_abort = true;
    }
    if arg1 >= 0 && name == "resize" {
        plan.may_abort = true;
    }
    return true;
}

// How many results a function declares: `-> A, B` is 2.
fn decl_result_count(db: const CompilerDb&, fn_node: i32) -> i32 {
    if db.nodes[fn_node].ret_count > 0 { return db.nodes[fn_node].ret_count; }
    let raw = trim_ascii_ws(text_of(db, db.nodes[fn_node].aux_span));
    if raw.len == 0 || raw == "void" { return 0; }
    var rest = raw;
    var n: i32 = 0;
    for step in inc_i64(raw.len) {
        let _, tail, has_comma = split_top_type_comma(rest);
        n = inc_i32(n);
        if !has_comma { break; }
        rest = tail;
    }
    return n;
}

// Whether an expression's value is used, followed up through what passes
// it on: a block it ends, an `if` or `match` branch, a `{ }` block. A
// statement before another drops it, as do a loop's or a `defer`'s body,
// and `let _ =`; a function body passes it to the function's result (the
// emitter returns the last statement of a function with results).
// Anything else uses it: an operand, an argument, a binding, a condition.
fn value_is_used(db: const CompilerDb&, node_id: i32) -> bool {
    var cur = node_id;
    for step in db.nodes.len {
        let p = db.nodes[cur].parent;
        guard p >= 0 && p < db.nodes.len else { return false; }
        let pk = db.nodes[p].kind;
        let is_block = db.nodes[cur].kind == AstKind.Block;
        if pk == AstKind.FnDecl { return decl_result_count(db, p) > 0; }
        if pk == AstKind.Block {
            guard db.nodes[cur].next < 0 else { return false; }
        } else if pk == AstKind.ForStmt || pk == AstKind.WhileStmt || pk == AstKind.LoopStmt || pk == AstKind.DeferStmt
            || pk == AstKind.GuardStmt {
            return !is_block;
        } else if pk == AstKind.LetDecl {
            return trim_ascii_ws(text_of(db, db.nodes[p].span)) != "_";
        } else if pk == AstKind.IfStmt || pk == AstKind.IfExpr || pk == AstKind.MatchStmt {
            guard db.nodes[p].first != cur else { return true; }
        } else if pk != AstKind.MatchArm && pk != AstKind.BlockExpr {
            return true;
        }
        cur = p;
    }
    return false;
}

// Whether a call gives all its results: to `let a, b = f()` or `a, b =
// f()`, to `return f()`, or to nothing (goose_spec.md §7.1). Anywhere else
// its value is used, it is the first.
fn call_gives_all_results(db: const CompilerDb&, node_id: i32) -> bool {
    let p = db.nodes[node_id].parent;
    guard p >= 0 && p < db.nodes.len else { return false; }
    let pk = db.nodes[p].kind;
    let lhs = trim_ascii_ws(text_of(db, db.nodes[p].span));
    if pk == AstKind.ReturnStmt && db.nodes[p].first == node_id && db.nodes[node_id].next < 0 { return true; }
    if pk == AstKind.LetDecl && ((db.nodes[p].extra_flags & LET_FLAG_MULTI) != 0 || slice_find(lhs, ",") >= 0) { return true; }
    if pk == AstKind.AssignStmt && ((db.nodes[p].flags & ASSIGN_FLAG_MULTI) != 0 || slice_find(lhs, ",") >= 0) { return true; }
    return !value_is_used(db, node_id);
}

fn check_call_node(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, node_id: i32) {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let sp = db.nodes[node_id].span;
    if name == "assert" && db.nodes[node_id].kind == AstKind.CallExpr {
        st.plans[plan_idx].may_abort = true;
        return;
    }
    if db.nodes[node_id].kind == AstKind.UfcsCallExpr && is_buf_ufcs_name(name) {
        if check_buf_ufcs_node(db, st.plans[plan_idx], node_id, name) {
            return;
        }
    }
    let callee_idx = find_plan_by_node(db, st, node_id);
    if callee_idx < 0 && calls_type_overload(db, st, node_id) {
        mark_skip_callee(st.plans[plan_idx], "overload the argument types do not pick: ", name, sp);
        return;
    }
    if is_builtin_extern_callee(db, st, node_id, callee_idx) && check_scalar_builtin_call(db, node_id) {
        return;
    }
    if callee_idx < 0 {
        if is_io_builtin(name) && db.nodes[node_id].kind == AstKind.CallExpr {
            guard st.allow_io else {
                mark_skip_callee(st.plans[plan_idx], "io builtin (use --io) ", name, sp);
                return;
            }
            let problem, at = io_builtin_call_problem(db, node_id);
            if problem.len > 0 {
                let quote = if at != node_id { trim_ascii_ws(text_of(db, db.nodes[at].span)) } else { "" };
                mark_skip_callee(st.plans[plan_idx], problem, quote, db.nodes[at].span);
                return;
            }
            if io_builtin_needs_io(name) {
                st.plans[plan_idx].may_abort = true;
                st.plans[plan_idx].uses_io = true;
            }
            return;
        }
        if check_scalar_builtin_call(db, node_id) {
            let base = strip_ns_prefix(name);
            if base == "div_euclid" || base == "rem" || base == "abort" || base == "panic" || base == "exit" {
                st.plans[plan_idx].may_abort = true;
            }
            return;
        }
        // abs and clamp, which Hiss does not define, were written as calls
        // to unknown Lean functions.
        let base = strip_ns_prefix(name);
        let unwritten = base == "abs" || base == "clamp";
        let what = if unwritten { "builtin hiss does not translate: " } else if is_name_text(name) { "call to unknown or stdlib fn " } else { "construct hiss does not parse: " };
        mark_skip_callee(st.plans[plan_idx], what, name, sp);
        return;
    }
    // Where one value goes, Goose takes the call's first result; hiss would
    // write the call as all of them.
    if decl_result_count(db, st.plans[callee_idx].fn_node) > 1 && !call_gives_all_results(db, node_id) {
        mark_skip_callee(st.plans[plan_idx], "call with several results as a value: ", name, sp);
        return;
    }
    if st.plans[callee_idx].mut_ref_count > 0 {
        if !check_call_mut_ref_aliasing(db, st, st.plans[plan_idx], node_id, callee_idx) {
            return;
        }
        if !check_extern_ref_args(db, st, plan_idx, node_id, callee_idx) {
            return;
        }
    }
    if call_needs_fit(db, st, node_id) { st.plans[plan_idx].may_abort = true; }
    if st.record_callees {
        st.callees.push(callee_idx);
    }
}

// A call of an extern fn whose calls hiss writes as a Hiss builtin
// (check_extern_header does not declare it). Any other extern is called as
// the opaque declaration it is.
fn is_builtin_extern_callee(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, pidx: i32) -> bool {
    guard pidx >= 0 && pidx < st.plans.len && is_extern_fn(db, st.plans[pidx].fn_node) else { return false; }
    return db.nodes[node_id].kind == AstKind.CallExpr && is_scalar_builtin_name(trim_ascii_ws(text_of(db, db.nodes[node_id].span)));
}

// An identifier that may name an element or a field of something larger:
// a reference parameter of the caller, or a `for &x` binder (an element of
// what the loop iterates).
fn arg_may_be_inner_ref(db: const CompilerDb&, arg: i32) -> bool {
    guard db.nodes[arg].kind == AstKind.Ident else { return false; }
    let sym = db.nodes[arg].ref_sym;
    if sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ParamSym {
        let pd = db.symbols[sym].decl_node;
        guard pd >= 0 && pd < db.nodes.len else { return true; }
        return parse_type_desc(db, text_of(db, db.nodes[pd].aux_span), db.nodes[pd].aux_span.file_id).is_ref;
    }
    let name = trim_ascii_ws(text_of(db, db.nodes[arg].span));
    var cur = db.nodes[arg].parent;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { return false; }
        if db.nodes[cur].kind == AstKind.ForStmt && for_ref_binder(db, cur) == name { return true; }
        cur = db.nodes[cur].parent;
    }
    return false;
}

// The C of an extern fn without `pure` may write past a reference into the
// array or struct around its referent (it has the pointer: goose-crypto's
// shim writes a block through a `u64&` to its first word), and hiss writes
// back the referent only. An element or a field is refused as a mutable
// argument already (check_call_mut_ref_aliasing), and a reference
// parameter or a `for &x` binder may be one, so neither is passed to such
// an extern's reference parameter. `extern pure fn` writes nothing through
// its parameters (goose_spec.md §7.10).
fn check_extern_ref_args(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, node_id: i32, callee_idx: i32) -> bool {
    let fn_n = st.plans[callee_idx].fn_node;
    guard is_extern_fn(db, fn_n) && !is_pure_extern_fn(db, fn_n) else { return true; }
    var p = db.nodes[fn_n].first;
    var a = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard p >= 0 && a >= 0 && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        let ptd = parse_type_desc(db, text_of(db, db.nodes[p].aux_span), db.nodes[p].aux_span.file_id);
        let is_ref_param = ptd.is_ref && !ptd.is_const && !ptd.is_buf && ptd.kind != TyKind.ByteBuf;
        if is_ref_param && arg_may_be_inner_ref(db, a) {
            let what = "reference parameter or for &x binder passed to extern fn ";
            mark_skip_callee(st.plans[plan_idx], what, trim_ascii_ws(text_of(db, db.nodes[node_id].span)), db.nodes[a].span);
            return false;
        }
        p = db.nodes[p].next;
        a = db.nodes[a].next;
    }
    return true;
}

recursive fn block_has_defer_hazard(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.ReturnStmt || k == AstKind.BreakStmt || k == AstKind.ContinueStmt || k == AstKind.UnresolvedHazard {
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
    guard p >= 0 && p < db.nodes.len && (db.nodes[p].kind == AstKind.Block || db.nodes[p].kind == AstKind.BlockExpr) else {
        return false;
    }
    let inner = db.nodes[node_id].first;
    guard inner >= 0 && inner < db.nodes.len && db.nodes[inner].kind == AstKind.Block else { return false; }
    return !block_has_defer_hazard(db, inner);
}

// A `{ ... }` block the emitter writes: one that is a statement of a block,
// or a value with nothing in it but its value, written as that value. A
// block used as a value with statements before it (`a[{ n++; 1 }]`, `let y
// = { let t = k; t * 3 };`) is not translated.
fn block_expr_is_written(db: const CompilerDb&, node_id: i32) -> bool {
    let p = db.nodes[node_id].parent;
    if p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.Block { return true; }
    let blk = db.nodes[node_id].first;
    guard blk >= 0 && blk < db.nodes.len && db.nodes[blk].kind == AstKind.Block else { return false; }
    let inner = db.nodes[blk].first;
    return inner >= 0 && inner < db.nodes.len && db.nodes[inner].next < 0 && !is_stmt_only_kind(db.nodes[inner].kind);
}

fn match_has_arm(db: const CompilerDb&, match_id: i32) -> bool {
    var c = db.nodes[match_id].first;
    for step in db.nodes.len {
        guard c >= 0 && c < db.nodes.len else { break; }
        if db.nodes[c].kind == AstKind.MatchArm { return true; }
        c = db.nodes[c].next;
    }
    return false;
}

// Whether no path through a block reaches its end: a statement of it
// leaves (stmt_leaves), with only guards whose else leaves before it. A
// guard without an else, or with one that reaches its end, skips the
// rest of the block where its condition is false (goose_spec.md §6.4),
// and the block then ends.
recursive fn block_leaves(db: const CompilerDb&, blk: i32) -> bool {
    guard blk >= 0 && blk < db.nodes.len else { return false; }
    if db.nodes[blk].kind != AstKind.Block { return stmt_leaves(db, blk); }
    var cur = db.nodes[blk].first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.GuardStmt && !guard_else_leaves(db, cur) { return false; }
        if stmt_leaves(db, cur) { return true; }
        cur = db.nodes[cur].next;
    }
    return false;
}

// Whether a `break`'s innermost construct it leaves is a `block { ... }`
// expression (goose_spec.md §6.4), not a loop.
fn breaks_out_of_block_expr(db: const CompilerDb&, node_id: i32) -> bool {
    var p = db.nodes[node_id].parent;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len else { return false; }
        let k = db.nodes[p].kind;
        if k == AstKind.ForStmt || k == AstKind.WhileStmt || k == AstKind.LoopStmt || k == AstKind.FnDecl { return false; }
        if k == AstKind.BlockExpr && slice_starts_with(trim_ascii_ws(text_of(db, db.nodes[p].span)), "block") { return true; }
        p = db.nodes[p].parent;
    }
    return false;
}

// A match arm whose pattern is a `const for` or `const if` (goose_spec.md
// §8.1), which the emitter would paste into Lean as Goose source.
recursive fn pattern_is_const_construct(db: const CompilerDb&, pat: i32, depth: i32) -> const u8[:] {
    guard pat >= 0 && pat < db.nodes.len && depth < 32 else { return ""; }
    let t = trim_ascii_ws(text_of(db, db.nodes[pat].span));
    if slice_starts_with(t, "const for") { return "const for arm"; }
    if slice_starts_with(t, "const if") { return "const if arm"; }
    var c = db.nodes[pat].first;
    for step in db.nodes.len {
        guard c >= 0 && c < db.nodes.len else { break; }
        let w = pattern_is_const_construct(db, c, inc_i32(depth));
        if w.len > 0 { return w; }
        c = db.nodes[c].next;
    }
    return "";
}

fn check_arm_const_construct(db: const CompilerDb&, plan: FnPlan&, arm: i32) -> bool {
    var pat = db.nodes[arm].extra_start;
    for step in db.nodes[arm].extra_count {
        guard pat >= 0 && pat < db.nodes.len else { break; }
        let w = pattern_is_const_construct(db, pat, 0);
        if w.len > 0 {
            mark_skip(plan, w, db.nodes[pat].span);
            return false;
        }
        pat = db.nodes[pat].next;
    }
    return true;
}

// Whether a statement never reaches its end: a `return`, `break` or
// `continue`, `abort()` or `panic()`, an `if` whose branches all leave,
// a block that does, a `loop` no `break` leaves (loop_falls). A `break`
// in a loop leaves the loop, not the block holding it.
recursive fn stmt_leaves(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.ReturnStmt || k == AstKind.BreakStmt || k == AstKind.ContinueStmt { return true; }
    if k == AstKind.Block { return block_leaves(db, node_id); }
    if k == AstKind.LoopStmt { return !loop_falls(db, node_id); }
    if k == AstKind.CallExpr {
        let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
        return name == "abort" || name == "panic";
    }
    guard k == AstKind.IfStmt else { return false; }
    let c = db.nodes[node_id].first;
    let t = if c >= 0 { db.nodes[c].next } else { -1 };
    let e = if t >= 0 { db.nodes[t].next } else { -1 };
    return e >= 0 && block_leaves(db, t) && block_leaves(db, e);
}

// Whether a guard's else block leaves (block_leaves), as in `guard c
// else { return; }`.
recursive fn guard_else_leaves(db: const CompilerDb&, node_id: i32) -> bool {
    let cond_n = db.nodes[node_id].first;
    let else_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    return else_n >= 0 && block_leaves(db, else_n);
}

// Whether a statement is a guard that skips statements after it in its
// block: `guard c; rest` is `if c { rest }`, and `guard c else { s }
// rest` is `if c { rest } else { s }` (goose_spec.md §6.4). Where `s`
// leaves, that is `if !c { s }` followed by `rest`.
fn guard_skips_rest(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len && db.nodes[node_id].kind == AstKind.GuardStmt else {
        return false;
    }
    return db.nodes[node_id].next >= 0 && !guard_else_leaves(db, node_id);
}

// What a `break` leaves: the innermost loop or `block { }` around it
// (goose_spec.md §6.4); -1 where there is none in its function.
fn break_target(db: const CompilerDb&, node_id: i32) -> i32 {
    var p = db.nodes[node_id].parent;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len else { return -1; }
        let k = db.nodes[p].kind;
        if k == AstKind.ForStmt || k == AstKind.WhileStmt || k == AstKind.LoopStmt { return p; }
        if k == AstKind.FnDecl { return -1; }
        if k == AstKind.BlockExpr && slice_starts_with(trim_ascii_ws(text_of(db, db.nodes[p].span)), "block") {
            return p;
        }
        p = db.nodes[p].parent;
    }
    return -1;
}

// Whether a loop can reach its end: a `break` in it leaves it, not a loop
// or `block` inside it. A `loop` with none runs until a `return` or an
// abort, or forever.
fn loop_falls(db: const CompilerDb&, loop_id: i32) -> bool {
    var cur = loop_id;
    for step in db.nodes.len {
        cur = advance_preorder(db, loop_id, cur);
        guard cur >= 0 else { return false; }
        if db.nodes[cur].kind == AstKind.BreakStmt && break_target(db, cur) == loop_id { return true; }
    }
    return true;
}

// An index or a slice of a value hiss does not take for an array: "index
// of a value that is no array or slice: p", "... of a type hiss does not
// infer: x".
fn mark_skip_not_array(db: const CompilerDb&, plan: FnPlan&, what: const u8[:], base: i32, sp: Span) {
    var why: u8[..256] = [];
    reason_push(why, what);
    let unknown = base < 0 || db.nodes[base].ty_kind == TyKind.Unknown;
    reason_push(why, if unknown { "of a value of a type hiss does not infer: " } else { "of a value that is no array or slice: " });
    if base >= 0 { push_quote(why, text_of(db, db.nodes[base].span)); }
    mark_skip(plan, why[..], sp);
}

fn check_unsupported_kind(db: const CompilerDb&, plan: FnPlan&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    let sp = db.nodes[node_id].span;
    if k == AstKind.BlockExpr && !block_expr_is_written(db, node_id) {
        mark_skip(plan, "block with statements as a value", sp);
        return true;
    }
    if k == AstKind.SliceExpr {
        let base = db.nodes[node_id].first;
        if base < 0 || !is_slice_or_buf_ty(db.nodes[base].ty_kind) {
            mark_skip_not_array(db, plan, "slice ", base, sp);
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
    // A break with a value lost it (`break 1`); one out of a `block`
    // expression, which Lean has not, breaks the loop around it or none.
    if k == AstKind.BreakStmt && (db.nodes[node_id].first >= 0 || breaks_out_of_block_expr(db, node_id)) {
        mark_skip(plan, if db.nodes[node_id].first >= 0 { "break with a value" } else { "break out of a block expression" }, sp);
        return true;
    }
    // A match whose arms the parser took none of (a `const for` around them
    // all) was written as its scrutinee alone.
    if k == AstKind.MatchStmt && !match_has_arm(db, node_id) {
        mark_skip(plan, "match whose arms hiss does not parse", sp);
        return true;
    }
    // Statements write_stmt has no translation for, which it would drop.
    if k == AstKind.YieldExpr || k == AstKind.ConstIf || k == AstKind.TrailingBlock {
        mark_skip(plan, if k == AstKind.YieldExpr { "yield" } else if k == AstKind.ConstIf { "const if" } else { "block argument" }, sp);
        return true;
    }
    if k == AstKind.UnresolvedHazard {
        var why: u8[..256] = [];
        reason_push(why, "construct hiss does not parse: ");
        push_quote(why, text_of(db, sp));
        mark_skip(plan, why[..], sp);
        return true;
    }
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
            mark_skip(plan, "for loop target", sp);
            return true;
        }
    }
    return false;
}

// Why hiss does not write a compound assignment (`v *= 2`, `n++`), or "":
// as binary_problem, on the target: one that is no number (elementwise on
// an array), or of a type the sema did not infer where the translation
// depends on it (`/=`, `%=`, shifts, checked arithmetic under --mode debug).
fn compound_problem(db: const CompilerDb&, node_id: i32, debug: bool) -> const u8[:] {
    let op = db.nodes[node_id].op_tok;
    guard op != TOK_ASSIGN && op != TOK_REBIND else { return ""; }
    let t = db.nodes[node_id].ty_kind;
    let bitwise = op == TOK_ANDEQ || op == TOK_OREQ || op == TOK_XOREQ;
    if t == TyKind.Unknown {
        let by_type = op == TOK_DIVEQ || op == TOK_MODEQ || op == TOK_SHLEQ || op == TOK_SHREQ;
        let checked = debug && (op == TOK_PLUSEQ || op == TOK_MINUSEQ || op == TOK_MULEQ || op == TOK_INC || op == TOK_DEC);
        return if by_type || checked { "compound assignment to a value of a type hiss does not infer: " } else { "" };
    }
    let ok = is_number_ty(t) || (bitwise && t == TyKind.Bool);
    return if ok { "" } else { "compound assignment to a value hiss does not take for a number: " };
}

// The global variable an assignment the sema flagged (ASSIGN_FLAG_GLOBAL)
// writes: the first of its targets' roots that names one.
fn global_target_name(db: const CompilerDb&, lhs: const u8[:], file_id: i32) -> const u8[:] {
    var rest = lhs;
    for step in inc_i64(lhs.len) {
        let part, tail, has_comma = split_at_str(rest, ",");
        let root = place_root_name(part);
        let sym = find_symbol_in_file(db, file_id, root);
        if sym >= 0 && sym < db.symbols.len && db.symbols[sym].is_var { return root; }
        if !has_comma { break; }
        rest = tail;
    }
    return place_root_name(lhs);
}

fn check_assign_stmt(db: const CompilerDb&, st: AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let op = db.nodes[node_id].op_tok;
    let sp = db.nodes[node_id].span;
    if op == TOK_REBIND { mark_skip(plan, "reference rebind .=", sp); return false; }
    let lhs = trim_ascii_ws(text_of(db, sp));
    if (db.nodes[node_id].flags & ASSIGN_FLAG_GLOBAL) != 0 {
        mark_skip_callee(plan, "assignment to global mutable variable ", global_target_name(db, lhs, sp.file_id), sp);
        return false;
    }
    if (db.nodes[node_id].flags & ASSIGN_FLAG_IMMUT) != 0 {
        mark_skip(plan, "assignment to immutable or loop binding", sp);
        return false;
    }
    if db.nodes[node_id].ty_kind == TyKind.Unsupported {
        mark_skip(plan, "field or index assignment", sp);
        return false;
    }
    if (db.nodes[node_id].flags & ASSIGN_FLAG_INDEX) != 0 {
        if op != TOK_ASSIGN || db.nodes[node_id].ty_kind == TyKind.Unknown {
            mark_skip(plan, "field or index assignment", sp);
            return false;
        }
        plan.may_abort = true;
        return true;
    }
    if slice_find(lhs, "[") >= 0 && (db.nodes[node_id].flags & ASSIGN_FLAG_MULTI) == 0 {
        mark_skip(plan, "field or index assignment", sp);
        return false;
    }
    if slice_find(lhs, ".") >= 0 && (db.nodes[node_id].flags & ASSIGN_FLAG_MULTI) == 0 {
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
    let problem = compound_problem(db, node_id, st.debug_mode);
    if problem.len > 0 {
        mark_skip_callee(plan, problem, lhs, sp);
        return false;
    }
    if (op == TOK_DIVEQ || op == TOK_MODEQ) && !is_float_ty(db.nodes[node_id].ty_kind) { plan.may_abort = true; }
    if st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
        if op == TOK_PLUSEQ || op == TOK_MINUSEQ || op == TOK_MULEQ || op == TOK_INC || op == TOK_DEC {
            plan.may_abort = true;
        }
    }
    if !check_limited_assign(db, plan, node_id) { return false; }
    if assign_fit_cap(db, node_id) >= 0 { plan.may_abort = true; }
    return true;
}

// Appends `s` with each run of whitespace one space, cut to 48 bytes with
// "...": an expression a reason quotes, which may be long (an array).
fn push_quote(buf: u8[..256]&, s: const u8[:]) {
    var short: u8[..256] = [];
    let _ = push_one_line(short, trim_ascii_ws(s));
    if short.len <= 48 {
        reason_push(buf, short[..]);
        return;
    }
    reason_push(buf, short[..45]);
    reason_push(buf, "...");
}

// "initializer: " `what` and a quote of the node: why a constant's
// initializer cannot be written in a `def`; returns the node.
fn init_reason(db: const CompilerDb&, why: u8[..256]&, what: const u8[:], node: i32, tail: const u8[:]) -> i32 {
    why.clear();
    reason_push(why, "initializer: ");
    reason_push(why, what);
    push_quote(why, text_of(db, db.nodes[node].span));
    reason_push(why, tail);
    return node;
}

// A name in a constant's initializer: a string, `default<T>()` of a type
// whose default value Lean gets right, or a constant hiss declares; -1, or
// the node, with why not.
recursive fn const_ident_problem(db: const CompilerDb&, node: i32, debug: bool, stack: i32[..32]&, why: u8[..256]&) -> i32 {
    let sp = db.nodes[node].span;
    let txt = trim_ascii_ws(text_of(db, sp));
    guard txt.len > 0 && txt[0] != '"' else { return -1; }
    if slice_starts_with(txt, "default<") {
        let tsp = db.nodes[node].aux_span;
        let td = parse_type_desc(db, text_of(db, tsp), tsp.file_id);
        if td.kind == TyKind.Unknown || td.kind == TyKind.Unsupported {
            return init_reason(db, why, "default<T>() type ", node, "");
        }
        return if default_value_is_exact(db, td, 0) { -1 } else { init_reason(db, why, "default value of ", node, "") };
    }
    let sym = find_symbol_in_file(db, sp.file_id, txt);
    guard sym >= 0 && sym < db.symbols.len else {
        return init_reason(db, why, if slice_find(txt, "::") >= 0 { "unresolved qualified symbol " } else { "unknown identifier " }, node, "");
    }
    let sk = db.symbols[sym].kind;
    guard sk == SymKind.ConstSym else {
        return init_reason(db, why, if sk == SymKind.FnSym { "function value " } else { "name of no value " }, node, "");
    }
    if db.symbols[sym].is_var { return init_reason(db, why, "global mutable variable ", node, ""); }
    for s in stack {
        if s == sym { return init_reason(db, why, "cyclic dependency on constant ", node, ""); }
    }
    let fl = db.symbols[sym].sym_flags;
    if (fl & SYM_FLAG_CONST_DONE) != 0 && (fl & SYM_FLAG_CONST_LEFT) == 0 { return -1; }
    var inner: u8[..256] = [];
    let bad, _ = const_problem(db, sym, debug, stack, inner);
    guard bad else { return -1; }
    let _ = init_reason(db, why, "constant ", node, ": ");
    reason_push(why, inner[..]);
    return node;
}

// Why a literal leaves Lean a field to fill wrongly (lit_left_out_field):
// "field default Drop.first", a default the structure does not declare, or
// "default value of Shape", one Lean's `default` gets wrong.
fn push_left_out_field(db: const CompilerDb&, lit: i32, lf: i32, buf: u8[..256]&) {
    if db.nodes[lf].first >= 0 {
        reason_push(buf, "field default ");
        reason_push(buf, strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[lit].span))));
        reason_push(buf, ".");
        reason_push(buf, trim_ascii_ws(text_of(db, db.nodes[lf].span)));
        return;
    }
    reason_push(buf, "default value of ");
    let _ = push_one_line(buf, trim_ascii_ws(text_of(db, db.nodes[lf].aux_span)));
}

// Why hiss does not write a struct or variant literal, in `why`: a struct
// it does not translate ("struct literal Opt: field Opt.a: i64?"), a
// variant of an enum it does not ("struct literal E.V: variant E.W: field
// w: i64?"), a type alias of a struct, a name of no struct. False if it
// writes it (lit_left_out_field aside).
fn struct_lit_problem(db: const CompilerDb&, lit: i32, why: u8[..256]&) -> bool {
    let sp = db.nodes[lit].span;
    let name = trim_ascii_ws(text_of(db, sp));
    let sym = find_symbol_in_file(db, sp.file_id, name);
    let vsym = variant_lit_sym(db, lit);
    let esym = if vsym >= 0 { db.symbols[vsym].ty_sym } else { -1 };
    let enum_ok = vsym < 0 || enum_is_supported(db, esym, 0);
    guard sym < 0 || !struct_is_supported(db, sym, 0) || !enum_ok else { return false; }
    reason_push(why, "struct literal ");
    let _ = push_one_line(why, name);
    if sym < 0 {
        reason_push(why, ": unknown type");
    } else if db.symbols[sym].kind == SymKind.TypeAliasSym {
        reason_push(why, ": type alias of ");
        let _ = push_one_line(why, trim_ascii_ws(text_of(db, db.symbols[sym].type_span)));
    } else if db.symbols[sym].kind == SymKind.StructSym || (vsym >= 0 && !struct_is_supported(db, sym, 0)) {
        push_struct_drop(db, sym, why);
    } else if esym >= 0 {
        let v, f = unsupported_enum_payload(db, esym);
        if v >= 0 {
            reason_push(why, ": ");
            push_variant_reason(db, esym, v, f, why);
        }
    }
    return true;
}

// A struct or variant literal in a constant's initializer: of a struct or
// enum hiss declares, leaving Lean no field to fill wrongly
// (lit_left_out_field); -1, or the node, with why not.
fn const_lit_problem(db: const CompilerDb&, node: i32, why: u8[..256]&) -> i32 {
    var lit_why: u8[..256] = [];
    if struct_lit_problem(db, node, lit_why) {
        why.clear();
        reason_push(why, "initializer: ");
        reason_push(why, lit_why[..]);
        return node;
    }
    let lf = lit_left_out_field(db, node);
    guard lf >= 0 else { return -1; }
    why.clear();
    reason_push(why, "initializer: ");
    push_left_out_field(db, node, lf, why);
    return node;
}

// What hiss cannot write of a constant's initializer in a `def`, which Lean
// evaluates outside `do`: a call, an operation that may abort (an integer
// `/` or `%`, an index, a debug-checked operation), a name hiss does not
// declare, a construct that needs a function's body. -1 if nothing, else
// the node, with why in `why`.
recursive fn const_init_problem(db: const CompilerDb&, node: i32, debug: bool, stack: i32[..32]&, why: u8[..256]&, depth: i32) -> i32 {
    guard node >= 0 && node < db.nodes.len else { return -1; }
    guard depth < 64 else { return init_reason(db, why, "expression nested too deep: ", node, ""); }
    let k = db.nodes[node].kind;
    let tk = db.nodes[node].ty_kind;
    let op = db.nodes[node].op_tok;
    if is_literal_kind(k) || k == AstKind.NullLit { return -1; }
    if k == AstKind.Ident { return const_ident_problem(db, node, debug, stack, why); }
    if k == AstKind.StructLit {
        let bad = const_lit_problem(db, node, why);
        if bad >= 0 { return bad; }
    } else if k == AstKind.FieldExpr {
        if is_enum_variant_expr(db, node) { return -1; }
        if tk == TyKind.Unknown || tk == TyKind.Unsupported { return init_reason(db, why, "field of a value of a type hiss does not infer: ", node, ""); }
    } else if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        return init_reason(db, why, "call to ", node, "");
    } else if k == AstKind.IndexExpr {
        return init_reason(db, why, "", node, ", which may abort");
    } else if k == AstKind.BinaryExpr {
        if !is_supported_bin_op(op) || tk == TyKind.Unsupported { return init_reason(db, why, "operator hiss does not translate: ", node, ""); }
        let problem = binary_problem(db, node, debug);
        if problem.len > 0 { return init_reason(db, why, problem, node, ""); }
        if (op == TOK_DIV || op == TOK_MOD) && !is_float_ty(tk) { return init_reason(db, why, "", node, ", which may abort"); }
        if debug && is_debug_checked_bin(op, tk) { return init_reason(db, why, "", node, ", which may abort (--mode debug)"); }
    } else if k == AstKind.UnaryExpr {
        let a = db.nodes[node].first;
        let lit = a >= 0 && db.nodes[a].kind == AstKind.IntLit;
        if op == TOK_AMP || tk == TyKind.Unsupported { return init_reason(db, why, "operator hiss does not translate: ", node, ""); }
        let problem = unary_problem(db, node, debug);
        if problem.len > 0 { return init_reason(db, why, problem, node, ""); }
        if debug && op == TOK_MINUS && is_signed_ty(tk) && !lit { return init_reason(db, why, "", node, ", which may abort (--mode debug)"); }
    } else if k == AstKind.CastExpr {
        if !is_scalar_ty_kind(tk) { return init_reason(db, why, "cast target: ", node, ""); }
        let problem = cast_problem(db, node);
        if problem.len > 0 { return init_reason(db, why, problem, node, ""); }
        let checked = debug && db.nodes[node].cast_mode == CastMode.CheckedAs && !is_float_ty(tk);
        if checked { return init_reason(db, why, "", node, ", which may abort (--mode debug)"); }
    } else if k != AstKind.ArrayLit && k != AstKind.FieldDecl {
        return init_reason(db, why, "construct hiss writes only in a function: ", node, "");
    }
    var child = db.nodes[node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        let bad = const_init_problem(db, child, debug, stack, why, inc_i32(depth));
        if bad >= 0 { return bad; }
        child = db.nodes[child].next;
    }
    return -1;
}

// Why hiss does not declare a `let` or `const` global, in `why`, and the
// node that is about: a global variable, a type it does not translate, an
// initializer it cannot write in a `def` (const_init_problem). False if it
// declares it.
recursive fn const_problem(db: const CompilerDb&, sym: i32, debug: bool, stack: i32[..32]&, why: u8[..256]&) -> bool, i32 {
    why.clear();
    let decl = db.symbols[sym].decl_node;
    guard decl >= 0 && decl < db.nodes.len else { reason_push(why, "declaration hiss does not parse"); return true, -1; }
    if db.symbols[sym].is_var { reason_push(why, "global mutable variable"); return true, decl; }
    if db.nodes[decl].op_tok == TOK_REBIND { reason_push(why, "reference binding .="); return true, decl; }
    let rhs = db.nodes[decl].first;
    guard rhs >= 0 && rhs < db.nodes.len else { reason_push(why, "declaration without a value"); return true, decl; }
    let tsp = db.symbols[sym].type_span;
    let raw = trim_ascii_ws(text_of(db, tsp));
    let td = const_value_desc(db, sym);
    if raw.len > 0 && (td.is_ref || !is_supported_value_ty(db, td, 0)) {
        type_reason(db, "type", raw, tsp.file_id, td, why);
        return true, decl;
    }
    if raw.len == 0 && td.kind != TyKind.IntLit && !is_supported_value_ty(db, td, 0) {
        return true, init_reason(db, why, "value of a type hiss does not translate: ", rhs, "");
    }
    guard stack.len < stack.cap else { reason_push(why, "constants nested too deep"); return true, decl; }
    stack.push(sym);
    let bad = const_init_problem(db, rhs, debug, stack, why, 0);
    stack.pop();
    return bad >= 0, bad;
}

// Whether a constant's initializer names no type and only constants
// declared before the module's types: literals, strings, operators and
// casts over them, `.len` of a string, `default<T>()` of a scalar.
recursive fn init_is_early(db: const CompilerDb&, node: i32, depth: i32) -> bool {
    guard node >= 0 && node < db.nodes.len else { return true; }
    guard depth < 64 else { return false; }
    let k = db.nodes[node].kind;
    if is_literal_kind(k) { return true; }
    if k == AstKind.Ident {
        let sp = db.nodes[node].span;
        let txt = trim_ascii_ws(text_of(db, sp));
        if txt.len > 0 && txt[0] == '"' { return true; }
        if slice_starts_with(txt, "default<") { return is_scalar_ty_kind(db.nodes[node].ty_kind); }
        let sym = find_symbol_in_file(db, sp.file_id, txt);
        return sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym && const_is_early(db, sym, inc_i32(depth));
    }
    if k == AstKind.FieldExpr {
        guard trim_ascii_ws(text_of(db, db.nodes[node].aux_span)) == "len" else { return false; }
    } else if k != AstKind.UnaryExpr && k != AstKind.BinaryExpr && k != AstKind.CastExpr {
        return false;
    }
    var child = db.nodes[node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if !init_is_early(db, child, inc_i32(depth)) { return false; }
        child = db.nodes[child].next;
    }
    return true;
}

// Whether a constant may come before the module's types, as a struct
// field default naming it needs (ident_default_in_structure): a scalar or a
// string, whose initializer is init_is_early. Any other is declared after
// them: a struct, an enum, an array.
recursive fn const_is_early(db: const CompilerDb&, sym: i32, depth: i32) -> bool {
    guard depth < 32 else { return false; }
    let td = const_value_desc(db, sym);
    let string = td.kind == TyKind.ByteSlice && td.array_kind == ArrayKind.Slice;
    guard td.kind == TyKind.IntLit || is_scalar_ty_kind(td.kind) || string else { return false; }
    let decl = db.symbols[sym].decl_node;
    let rhs = if decl >= 0 && decl < db.nodes.len { db.nodes[decl].first } else { -1 };
    return init_is_early(db, rhs, depth);
}

// Classifies every `let` and `const` global once, before any function is
// analyzed (SYM_FLAG_CONST_*): whether hiss declares it, and whether before
// or after the module's types.
fn classify_consts(db: CompilerDb&, debug: bool) {
    var stack: i32[..32] = [];
    var why:   u8[..256] = [];
    for i in db.symbols.len {
        guard db.symbols[i].kind == SymKind.ConstSym else { continue; }
        stack.clear();
        let bad, _ = const_problem(db, i as i32, debug, stack, why);
        var fl = db.symbols[i].sym_flags | SYM_FLAG_CONST_DONE;
        if bad {
            fl = fl | SYM_FLAG_CONST_LEFT;
        } else if !const_is_early(db, i as i32, 0) {
            fl = fl | SYM_FLAG_CONST_LATE;
        }
        db.symbols[i].sym_flags = fl;
    }
}

// Whether hiss declares a constant: classify_consts said so, or, where it
// has not run yet, const_problem does.
recursive fn const_is_declared(db: const CompilerDb&, sym: i32) -> bool {
    guard sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym && !db.symbols[sym].is_var else { return false; }
    let fl = db.symbols[sym].sym_flags;
    if (fl & SYM_FLAG_CONST_DONE) != 0 { return (fl & SYM_FLAG_CONST_LEFT) == 0; }
    var stack: i32[..32] = [];
    var why:   u8[..256] = [];
    let bad, _ = const_problem(db, sym, false, stack, why);
    return !bad;
}

// Whether a constant comes after the module's types (const_is_early).
fn const_is_late(db: const CompilerDb&, sym: i32) -> bool {
    let fl = db.symbols[sym].sym_flags;
    if (fl & SYM_FLAG_CONST_DONE) != 0 { return (fl & SYM_FLAG_CONST_LATE) != 0; }
    return !const_is_early(db, sym, 0);
}

fn record_ident_const(db: const CompilerDb&, st: AnalysisState&, file_id: i32, txt: const u8[:]) {
    let p = trim_ascii_ws(txt);
    guard p.len > 0 && p != "_" && p[0] != '\'' && p[0] != '"' && p[0] != '-' else { return; }
    let sym = find_symbol_in_file(db, file_id, p);
    guard const_is_declared(db, sym) else { return; }
    record_used_type(db, st, const_value_desc(db, sym), 0);
    push_unique_i32(st.used_consts, sym);
}

// The names in a match pattern that may be constants (goose_spec.md §8.1):
// each item of a list, a variant or a constant (`-LIMIT` too), both bounds
// of a range.
recursive fn collect_pat_names(db: const CompilerDb&, pat_id: i32, out: Span[>..]&) {
    guard pat_id >= 0 && pat_id < db.nodes.len else { return; }
    let pk = db.nodes[pat_id].kind;
    if pk == AstKind.PatVariant && db.nodes[pat_id].aux_span.len == 0 {
        out.push(db.nodes[pat_id].span);
        return;
    }
    guard pk == AstKind.PatOr || pk == AstKind.PatRange else { return; }
    var child = db.nodes[pat_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if pk == AstKind.PatOr { collect_pat_names(db, child, out); }
        else { out.push(db.nodes[child].span); }
        child = db.nodes[child].next;
    }
}

// A pattern name without its sign, or "" for a literal or `_`.
fn pat_const_name(raw: const u8[:]) -> const u8[:] {
    var p = trim_ascii_ws(raw);
    if p.len > 1 && p[0] == '-' { p = trim_ascii_ws(p[1..]); }
    guard p.len > 0 && p != "_" && p[0] != '\'' && (p[0] < '0' || p[0] > '9') else { return ""; }
    return p;
}

fn record_match_arm_consts(db: const CompilerDb&, st: AnalysisState&, arm_id: i32) {
    guard db.nodes[arm_id].extra_count > 0 else { return; }
    var names: Span[>..] = [];
    collect_pat_names(db, db.nodes[arm_id].extra_start, names);
    for sp in names {
        let p = pat_const_name(text_of(db, sp));
        if p.len > 0 { record_ident_const(db, st, sp.file_id, p); }
    }
}

fn is_const_name(p: const u8[:]) -> bool {
    for b in p {
        let ok = (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_' || b == ':';
        if !ok { return false; }
    }
    return p.len > 0;
}

// Over an integer, the names in a match pattern are constants (goose_spec.md
// §8.1). One that nothing resolves, a constant of a module that was not
// loaded, say, skips the function, as it does in an expression.
fn check_match_arm_consts(db: const CompilerDb&, st: AnalysisState&, plan: FnPlan&, arm_id: i32) -> bool {
    record_match_arm_consts(db, st, arm_id);
    let m = db.nodes[arm_id].parent;
    let scrut = if m >= 0 && m < db.nodes.len { db.nodes[m].first } else { -1 };
    guard !plan.is_mono && db.nodes[arm_id].extra_count > 0 && scrut >= 0 && scrut < db.nodes.len else { return true; }
    guard is_int_or_lit(db.nodes[scrut].ty_kind) else { return true; }
    var names: Span[>..] = [];
    collect_pat_names(db, db.nodes[arm_id].extra_start, names);
    for sp in names {
        let p = pat_const_name(text_of(db, sp));
        if !is_const_name(p) || find_symbol_in_file(db, sp.file_id, p) >= 0 { continue; }
        if slice_find(p, "::") >= 0 { mark_skip_callee(plan, "unresolved qualified symbol ", p, sp); }
        else { mark_skip_callee(plan, "unknown identifier ", p, sp); }
        return false;
    }
    return true;
}

recursive fn collect_expr_consts(db: const CompilerDb&, st: AnalysisState&, node_id: i32) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.Ident {
        record_ident_const(db, st, db.nodes[node_id].span.file_id, text_of(db, db.nodes[node_id].span));
    } else if k == AstKind.FieldExpr && is_enum_or_variant_ty(db.nodes[node_id].ty_kind) {
        record_used_type(db, st, TypeDesc { kind: db.nodes[node_id].ty_kind, sym_id: db.nodes[node_id].ty_sym, .. }, 0);
    } else if k == AstKind.StructLit && db.nodes[node_id].ty_sym >= 0 {
        record_used_type(db, st, TypeDesc { kind: TyKind.Struct, sym_id: db.nodes[node_id].ty_sym, .. }, 0);
    } else if k == AstKind.MatchArm {
        record_match_arm_consts(db, st, node_id);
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
    cyc:     bool&,
) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    if db.nodes[node_id].kind == AstKind.Ident {
        let sym = find_symbol_in_file(db, db.nodes[node_id].span.file_id, trim_ascii_ws(text_of(db, db.nodes[node_id].span)));
        let idx = find_used_const_idx(st, sym);
        if idx >= 0 {
            if vis[idx] == 1 { cyc = true; return; }
            if vis[idx] == 0 { dfs_const_topo(db, st, idx, vis, sorted, cyc); }
        }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        collect_const_rhs_deps(db, st, child, vis, sorted, cyc);
        child = db.nodes[child].next;
    }
}

recursive fn dfs_const_topo(
    db:     const CompilerDb&,
    st:     const AnalysisState&,
    idx:    i32,
    vis:    u8[>..]&,
    sorted: i32[>..]&,
    cyc:    bool&,
) {
    guard idx >= 0 && idx < st.used_consts.len else { return; }
    if vis[idx] == 1 { cyc = true; return; }
    if vis[idx] == 2 { return; }
    vis[idx] = 1;
    let sym_id = st.used_consts[idx];
    let decl_n = db.symbols[sym_id].decl_node;
    if decl_n >= 0 && decl_n < db.nodes.len {
        collect_const_rhs_deps(db, st, db.nodes[decl_n].first, vis, sorted, cyc);
    }
    vis[idx] = 2;
    sorted.push(sym_id);
}

fn close_and_sort_consts(db: const CompilerDb&, st: AnalysisState&) -> bool {
    for ti in st.used_types.len {
        let sym_id = st.used_types[ti];
        if db.symbols[sym_id].kind != SymKind.StructSym { continue; }
        let snode = db.symbols[sym_id].decl_node;
        guard snode >= 0 && snode < db.nodes.len else { continue; }
        var f = db.nodes[snode].first;
        for step in db.nodes.len {
            guard f >= 0 && f < db.nodes.len else { break; }
            if db.nodes[f].kind == AstKind.FieldDecl && default_in_structure(db, db.nodes[f].first, 0) {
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
    var has_cyc = false;
    for i in st.used_consts.len { vis.push(0); }
    for i in st.used_consts.len {
        if vis[i] == 0 {
            dfs_const_topo(db, st, i as i32, vis, sorted, has_cyc);
        }
    }
    st.used_consts.clear();
    for i in sorted.len { st.used_consts.push(sorted[i]); }
    return !has_cyc;
}

// The identifier at the root of a place, the variable a write to it lands
// on: `x` of `x`, `x.f`, `x[i]` and `x.f[i].g`; -1 for any other expression.
recursive fn place_root(db: const CompilerDb&, node_id: i32) -> i32 {
    guard node_id >= 0 && node_id < db.nodes.len else { return -1; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.Ident { return node_id; }
    if k == AstKind.FieldExpr || k == AstKind.IndexExpr { return place_root(db, db.nodes[node_id].first); }
    return -1;
}

// The identifier at the root of a variable or field path, `x` of `x` and
// `x.f.g`; -1 for anything else (an element, a slice, a call's result).
recursive fn field_path_root(db: const CompilerDb&, node_id: i32) -> i32 {
    guard node_id >= 0 && node_id < db.nodes.len else { return -1; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.Ident { return node_id; }
    if k == AstKind.FieldExpr { return field_path_root(db, db.nodes[node_id].first); }
    return -1;
}

fn push_place_root(db: const CompilerDb&, node_id: i32, out: u8[..64][>..]&) {
    let r = place_root(db, node_id);
    if r >= 0 { push_unique_name64(out, trim_ascii_ws(text_of(db, db.nodes[r].span))); }
}

// The target of an assignment that starts at `start`, the targets separated
// by top-level commas (`x`, `x.f`, `x[i]`, `a, b`): its root variable
// (`x`), whether it is the whole variable (no `.` or `[`), and where the
// next target starts.
fn next_assign_target(lhs: const u8[:], start: i64) -> const u8[:], bool, i64 {
    var root_end: i64 = -1;
    var depth:    i32 = 0;
    for i in sub_i64(inc_i64(lhs.len), start) {
        let at = add_i64(start, i);
        let b: u8 = if at < lhs.len { lhs[at] } else { ',' };
        if depth == 0 && (b == '.' || b == '[') && root_end < 0 { root_end = at; }
        if b == '(' || b == '[' { depth = inc_i32(depth); }
        else if (b == ')' || b == ']') && depth > 0 { depth = dec_i32(depth); }
        else if b == ',' && depth == 0 {
            let end = if root_end >= 0 { root_end } else { at };
            return trim_ascii_ws(lhs[start..end]), root_end < 0, inc_i64(at);
        }
    }
    return "", false, inc_i64(lhs.len);
}

// The callee's first parameter, if the call passes mutable references; -1
// otherwise. Parameters and arguments then go pairwise from it and from the
// call's first child.
fn mut_ref_call_params(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> i32 {
    let pidx = find_plan_by_node(db, st, node_id);
    guard pidx >= 0 && pidx < st.plans.len && st.plans[pidx].mut_ref_count > 0 else { return -1; }
    return db.nodes[st.plans[pidx].fn_node].first;
}

fn is_mut_ref_param_node(db: const CompilerDb&, p: i32) -> bool {
    let sp = db.nodes[p].aux_span;
    return is_mut_ref_param(parse_type_desc(db, text_of(db, sp), sp.file_id));
}

// Whether a call passes the variable `name` to a mutable reference parameter.
fn call_writes_through_mut_ref(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, name: const u8[:]) -> bool {
    var p = mut_ref_call_params(db, st, node_id);
    var a = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard p >= 0 && a >= 0 && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        if is_mut_ref_param_node(db, p) {
            let r = place_root(db, a);
            if r >= 0 && trim_ascii_ws(text_of(db, db.nodes[r].span)) == name { return true; }
        }
        p = db.nodes[p].next;
        a = db.nodes[a].next;
    }
    return false;
}

fn push_mut_ref_arg_roots(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, out: u8[..64][>..]&) {
    var p = mut_ref_call_params(db, st, node_id);
    var a = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard p >= 0 && a >= 0 && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        if is_mut_ref_param_node(db, p) { push_place_root(db, a, out); }
        p = db.nodes[p].next;
        a = db.nodes[a].next;
    }
}

// The name a `for &x` loop binds, or "" for another loop.
fn for_ref_binder(db: const CompilerDb&, node_id: i32) -> const u8[:] {
    guard (db.nodes[node_id].flags & FOR_FLAG_REF) != 0 && db.nodes[node_id].extra_count > 0 else { return ""; }
    let b = db.nodes[node_id].extra_start;
    guard b >= 0 && b < db.nodes.len else { return ""; }
    let n = trim_ascii_ws(text_of(db, db.nodes[b].span));
    return if n == "_" { "" } else { n };
}

// Which assignments subtree_writes_root counts.
const WRITES_NO_ASSIGN:  u8 = 0;  // none: only calls and loops write
const WRITES_INTO:       u8 = 1;  // into the variable: `s[i] = v`, `s.f = v`
const WRITES_ANY_ASSIGN: u8 = 2;  // and of the whole variable: `s = t`

// Whether a subtree writes the variable `name`: an assignment (as `assigns`
// says), a buffer method on it, a mutable reference argument, a `for &x`
// loop over it whose body writes `x`. Assigning a slice variable another
// slice (`s = s[1..]`) writes nothing through it.
recursive fn subtree_writes_root(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    name:    const u8[:],
    assigns: u8,
) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len && name.len > 0 else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.AssignStmt && assigns != WRITES_NO_ASSIGN {
        let lhs = text_of(db, db.nodes[node_id].span);
        var at: i64 = 0;
        for step in inc_i64(lhs.len) {
            guard at <= lhs.len else { break; }
            let root, whole, next = next_assign_target(lhs, at);
            if root == name && (assigns == WRITES_ANY_ASSIGN || !whole) { return true; }
            at = next;
        }
    }
    if k == AstKind.UfcsCallExpr && is_buf_ufcs_name(trim_ascii_ws(text_of(db, db.nodes[node_id].span))) {
        let r = place_root(db, db.nodes[node_id].first);
        if r >= 0 && trim_ascii_ws(text_of(db, db.nodes[r].span)) == name { return true; }
    }
    if (k == AstKind.CallExpr || k == AstKind.UfcsCallExpr) && call_writes_through_mut_ref(db, st, node_id, name) {
        return true;
    }
    if k == AstKind.ForStmt {
        let binder = for_ref_binder(db, node_id);
        let iter_n = db.nodes[node_id].first;
        let body_n = if iter_n >= 0 { db.nodes[iter_n].next } else { -1 };
        if binder.len > 0 {
            let r = place_root(db, iter_n);
            if r >= 0 && trim_ascii_ws(text_of(db, db.nodes[r].span)) == name && subtree_writes_root(db, st, body_n, binder, WRITES_ANY_ASSIGN) {
                return true;
            }
            // The body's `name` is the binder, not the variable.
            if binder == name { return subtree_writes_root(db, st, iter_n, name, assigns); }
        }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_writes_root(db, st, child, name, assigns) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// The variables a subtree writes, by name (subtree_writes_root, rebinding
// included). A name written in one scope counts in every scope, so the list
// may hold more than is written.
recursive fn collect_written_names(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, out: u8[..64][>..]&) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.AssignStmt {
        let lhs = text_of(db, db.nodes[node_id].span);
        var at: i64 = 0;
        for step in inc_i64(lhs.len) {
            guard at <= lhs.len else { break; }
            let root, _, next = next_assign_target(lhs, at);
            push_unique_name64(out, root);
            at = next;
        }
    }
    if k == AstKind.UfcsCallExpr && is_buf_ufcs_name(trim_ascii_ws(text_of(db, db.nodes[node_id].span))) {
        push_place_root(db, db.nodes[node_id].first, out);
    }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr { push_mut_ref_arg_roots(db, st, node_id, out); }
    if k == AstKind.ForStmt {
        let binder = for_ref_binder(db, node_id);
        let iter_n = db.nodes[node_id].first;
        if binder.len > 0 && iter_n >= 0 && subtree_writes_root(db, st, db.nodes[iter_n].next, binder, WRITES_ANY_ASSIGN) {
            push_place_root(db, iter_n, out);
        }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        collect_written_names(db, st, child, out);
        child = db.nodes[child].next;
    }
}

// Whether a `let`, `var`, loop binder or match binder in a subtree declares
// `name`. Lean refuses to shadow a variable bound `let mut`, which Goose
// allows, so hiss binds a variable `let mut` only if nothing in its scope
// declares its name again.
recursive fn subtree_declares_name(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.LetDecl {
        var rest = text_of(db, db.nodes[node_id].span);
        for step in inc_i64(rest.len) {
            let part, tail, has_comma = split_at_str(rest, ",");
            if trim_ascii_ws(part) == name { return true; }
            if !has_comma { break; }
            rest = tail;
        }
    }
    if k == AstKind.ForStmt {
        var b = db.nodes[node_id].extra_start;
        for bi in db.nodes[node_id].extra_count {
            guard b >= 0 && b < db.nodes.len else { break; }
            if trim_ascii_ws(text_of(db, db.nodes[b].span)) == name { return true; }
            b = db.nodes[b].next;
        }
    }
    if k == AstKind.MatchArm && db.nodes[node_id].extra_count > 0 {
        let pat = db.nodes[node_id].extra_start;
        if pat >= 0 && pat < db.nodes.len && db.nodes[pat].kind == AstKind.PatVariant {
            let bn = db.nodes[pat].first;
            if bn >= 0 && bn < db.nodes.len && trim_ascii_ws(text_of(db, db.nodes[bn].span)) == name { return true; }
        }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_declares_name(db, child, name) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// Whether a statement after `node_id` in its block declares `name`, or
// anything within one.
fn later_declares_name(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> bool {
    var cur = db.nodes[node_id].next;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if subtree_declares_name(db, cur, name) { return true; }
        cur = db.nodes[cur].next;
    }
    return false;
}

// Evaluation order (goose_spec.md §2). Goose evaluates operands, arguments
// and fields left to right, and reads a by-value operand before the
// operands after it run. hiss writes a call that writes a variable (its
// mutable reference arguments) or a buffer method that does (`xs.pop()`)
// as statements before the one that holds it, so an operand before it
// would read what it wrote: the emitter binds such an operand to a
// temporary first (operand_read_before_write). A view (a slice, a
// reference, the array an index or slice reads) is read where it is used,
// after the operands that follow it, as hiss reads it, but keeps the
// length the array had: of an array whose length can change, or of a slice
// expression, which hiss copies, it skips the function
// (check_view_before_write).

// The variables written while `first` is evaluated and, with `chain`, the
// operands after it: what hiss binds before the statement holding them
// (collect_written_names).
fn collect_operand_writes(db: const CompilerDb&, st: const AnalysisState&, first: i32, chain: bool, out: u8[..64][>..]&) {
    var cur = first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        collect_written_names(db, st, cur, out);
        guard chain else { break; }
        cur = db.nodes[cur].next;
    }
}

// Whether a subtree reads the variable `name` for its value: an
// identifier, but not one passed to a mutable reference parameter, whose
// call hiss writes before the value is used.
recursive fn subtree_reads_name(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.Ident { return trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == name; }
    var p = if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr { mut_ref_call_params(db, st, node_id) } else { -1 };
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        let in_param = p >= 0 && db.nodes[p].kind == AstKind.ParamDecl;
        let by_ref = in_param && db.nodes[child].kind == AstKind.Ident && is_mut_ref_param_node(db, p);
        if !by_ref && subtree_reads_name(db, st, child, name) { return true; }
        p = if in_param { db.nodes[p].next } else { -1 };
        child = db.nodes[child].next;
    }
    return false;
}

// Whether `node_id`, evaluated before `later` (and, with `chain`, the
// operands after it), reads a variable one of them writes.
fn operand_read_before_write(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, later: i32, chain: bool) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len && later >= 0 && later < db.nodes.len else { return false; }
    var names: u8[..64][>..] = [];
    collect_operand_writes(db, st, later, chain, names);
    for n in names {
        if subtree_reads_name(db, st, node_id, n[..]) { return true; }
    }
    return false;
}

// Whether evaluating `node_id` writes the variable `name`.
fn operand_writes_name(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, name: const u8[:]) -> bool {
    var names: u8[..64][>..] = [];
    collect_operand_writes(db, st, node_id, false, names);
    return str_in_list(names, name);
}

// Whether a destination of type `td` views its value instead of taking a
// copy: a reference or a slice (goose_spec.md §4.1, §7.2).
fn dest_is_view(td: TypeDesc) -> bool {
    return td.is_ref || td.array_kind == ArrayKind.Slice;
}

// Whether a destination of type `td` is a slice, a view that keeps the
// length its array had (goose_spec.md §3.10); a reference to a whole array
// sees it grow (§5.1).
fn dest_is_slice(td: TypeDesc) -> bool {
    return td.array_kind == ArrayKind.Slice && !td.is_ref;
}

// The type of the parameter that a call's `i`-th argument (the receiver of
// `x.f(a)` is the first) binds; Unknown for a builtin's.
fn call_param_desc(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, i: i32) -> TypeDesc {
    let pidx = find_plan_by_node(db, st, node_id);
    guard pidx >= 0 && pidx < st.plans.len else { return unknown_ty(); }
    var p = db.nodes[st.plans[pidx].fn_node].first;
    var at: i32 = 0;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        if at == i {
            let sp = db.nodes[p].aux_span;
            return parse_type_desc(db, text_of(db, sp), sp.file_id);
        }
        at = inc_i32(at);
        p = db.nodes[p].next;
    }
    return unknown_ty();
}

// Whether a call's argument `arg` is the array a buffer method (`push`,
// `append`, `pop`...) works on: its destination, which Goose resolves
// first and writes last (goose_spec.md §2), as hiss does.
fn is_buf_method_recv(db: const CompilerDb&, node_id: i32, arg: i32) -> bool {
    guard db.nodes[node_id].kind == AstKind.UfcsCallExpr && db.nodes[node_id].first == arg else { return false; }
    return is_buf_ufcs_name(trim_ascii_ws(text_of(db, db.nodes[node_id].span)));
}

// Whether a call's `i`-th argument `arg` is no copy of what it names: bound
// to a reference or slice parameter, an array a builtin reads, or a buffer
// method's array.
fn call_arg_is_view(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, arg: i32, i: i32) -> bool {
    if is_buf_method_recv(db, node_id, arg) { return true; }
    let pidx = find_plan_by_node(db, st, node_id);
    guard pidx >= 0 && pidx < st.plans.len else { return is_slice_or_buf_ty(db.nodes[arg].ty_kind); }
    return dest_is_view(call_param_desc(db, st, node_id, i));
}

// Whether a call's `i`-th argument `arg` is a slice of what it names:
// bound to a slice parameter, or an array a builtin reads (not a buffer
// method's array).
fn call_arg_is_slice(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, arg: i32, i: i32) -> bool {
    if is_buf_method_recv(db, node_id, arg) { return false; }
    let pidx = find_plan_by_node(db, st, node_id);
    guard pidx >= 0 && pidx < st.plans.len else { return is_slice_or_buf_ty(db.nodes[arg].ty_kind); }
    return dest_is_slice(call_param_desc(db, st, node_id, i));
}

// The declared type of the field that a struct literal's field `f` writes.
fn lit_field_desc(db: const CompilerDb&, lit: i32, f: i32) -> TypeDesc {
    let decl = struct_lit_decl(db, lit);
    guard decl >= 0 else { return unknown_ty(); }
    let fname = trim_ascii_ws(text_of(db, db.nodes[f].span));
    var d = db.nodes[decl].first;
    for step in db.nodes.len {
        guard d >= 0 && d < db.nodes.len else { break; }
        if db.nodes[d].kind == AstKind.FieldDecl && trim_ascii_ws(text_of(db, db.nodes[d].span)) == fname {
            let sp = db.nodes[d].aux_span;
            return parse_type_desc(db, text_of(db, sp), sp.file_id);
        }
        d = db.nodes[d].next;
    }
    return unknown_ty();
}

// The declared type of a function's `i`-th result.
fn fn_result_desc(db: const CompilerDb&, fn_node: i32, i: i32) -> TypeDesc {
    guard fn_node >= 0 && fn_node < db.nodes.len else { return unknown_ty(); }
    let sp = db.nodes[fn_node].aux_span;
    var rest = trim_ascii_ws(text_of(db, sp));
    for at in inc_i32(i) {
        guard rest.len > 0 else { break; }
        let part, tail, has_comma = split_top_type_comma(rest);
        if at == i { return parse_type_desc(db, part, sp.file_id); }
        guard has_comma else { break; }
        rest = tail;
    }
    return unknown_ty();
}

// The function a node is in.
fn enclosing_fn(db: const CompilerDb&, node_id: i32) -> i32 {
    var cur = node_id;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { return -1; }
        if db.nodes[cur].kind == AstKind.FnDecl { return cur; }
        cur = db.nodes[cur].parent;
    }
    return -1;
}

// Whether a view of an operand keeps its elements where hiss reads them:
// a variable, field or element (not a slice expression, whose elements
// hiss copies) of a fixed array or a slice, whose length never changes
// (goose_spec.md §3.3), or of a value that is no array.
fn view_keeps_length(db: const CompilerDb&, node_id: i32) -> bool {
    guard db.nodes[node_id].kind != AstKind.SliceExpr else { return false; }
    guard is_slice_or_buf_ty(db.nodes[node_id].ty_kind) else { return true; }
    let ak = db.nodes[node_id].array_kind;
    return ak == ArrayKind.Fixed || ak == ArrayKind.Slice;
}

// An operand `node_id`, a slice (`is_slice`) evaluated before `later`
// (and, with `chain`, the operands after it), of an array one of them
// writes, which hiss cannot give as Goose does (view_keeps_length): Goose
// keeps the length the array had (goose_spec.md §2, §3.10), and the
// elements of a slice expression as they are when it is used. Skips the
// function.
fn check_view_before_write(
    db:       const CompilerDb&,
    st:       const AnalysisState&,
    plan:     FnPlan&,
    node_id:  i32,
    later:    i32,
    chain:    bool,
    is_slice: bool,
) -> bool {
    guard is_slice && node_id >= 0 && node_id < db.nodes.len && later >= 0 && !view_keeps_length(db, node_id) else { return true; }
    let base = if db.nodes[node_id].kind == AstKind.SliceExpr { db.nodes[node_id].first } else { node_id };
    let r = place_root(db, base);
    guard r >= 0 else { return true; }
    let root = trim_ascii_ws(text_of(db, db.nodes[r].span));
    var names: u8[..64][>..] = [];
    collect_operand_writes(db, st, later, chain, names);
    guard str_in_list(names, root) else { return true; }
    mark_skip_callee(plan, "view of an array before an operand that writes it: ", root, db.nodes[node_id].span);
    return false;
}

// Whether `child`, the `i`-th operand of a call, a literal or a `return`,
// is a slice of what it names: an argument bound to a slice
// (call_arg_is_slice), a literal's slice field, a slice result, a slice
// expression an array literal holds.
fn listed_operand_is_slice(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, child: i32, i: i32) -> bool {
    let k = db.nodes[node_id].kind;
    if k == AstKind.StructLit {
        return db.nodes[child].kind == AstKind.FieldDecl && dest_is_slice(lit_field_desc(db, node_id, child));
    }
    if k == AstKind.ReturnStmt { return dest_is_slice(fn_result_desc(db, enclosing_fn(db, node_id), i)); }
    if k == AstKind.ArrayLit { return db.nodes[child].kind == AstKind.SliceExpr; }
    return call_arg_is_slice(db, st, node_id, child, i);
}

// The operands of a call, a literal or a `return`, in order
// (check_view_before_write); a struct literal's field holds its value.
fn check_listed_views(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let is_lit = db.nodes[node_id].kind == AstKind.StructLit;
    var c = db.nodes[node_id].first;
    var i: i32 = 0;
    for step in db.nodes.len {
        guard c >= 0 && c < db.nodes.len else { break; }
        let v = if is_lit { db.nodes[c].first } else { c };
        let sl = listed_operand_is_slice(db, st, node_id, c, i);
        guard check_view_before_write(db, st, plan, v, db.nodes[c].next, true, sl) else { return false; }
        i = inc_i32(i);
        c = db.nodes[c].next;
    }
    return true;
}

// The slices among a node's operands that a later operand writes
// (check_view_before_write): the arguments a call binds to a slice, a
// literal's slice fields, a slice result, an array operand of an operator,
// the array an index or slice reads, and the array an element assignment
// writes into, which Goose resolves before the right-hand side.
fn check_operand_views(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr || k == AstKind.StructLit || k == AstKind.ReturnStmt
        || k == AstKind.ArrayLit {
        return check_listed_views(db, st, plan, node_id);
    }
    let c0 = db.nodes[node_id].first;
    guard c0 >= 0 else { return true; }
    let op = db.nodes[node_id].op_tok;
    if k == AstKind.BinaryExpr && op != TOK_ANDAND && op != TOK_OROR {
        return check_view_before_write(db, st, plan, c0, db.nodes[c0].next, false, is_slice_or_buf_ty(db.nodes[c0].ty_kind));
    }
    if k == AstKind.IndexExpr || k == AstKind.SliceExpr {
        return check_view_before_write(db, st, plan, c0, db.nodes[c0].next, true, true);
    }
    if k == AstKind.AssignStmt && (db.nodes[node_id].flags & ASSIGN_FLAG_INDEX) != 0 {
        // The right-hand side is the first child; the array and the index follow.
        return check_view_before_write(db, st, plan, db.nodes[c0].next, c0, false, true);
    }
    return true;
}

// Limited arrays (goose_spec.md §4.2, §4.4, §5.3). A `T[..k]` built or
// assigned from an array of another kind takes its elements, and aborts
// past its capacity: hiss holds it as an `Array`, so it checks such a value
// with Hiss.toBounded where its length may exceed `k` (bounded_fit_cap).
// A `T[..]` takes its capacity from the value it is built from, which its
// type does not give: assigning one skips the function.

// The most elements a value can have, where its form or type says: an
// array literal's count, a string literal's length (escapes counted in
// full), a fixed array's length, a limited array's capacity; -1 where
// nothing does.
fn value_max_len(db: const CompilerDb&, node_id: i32) -> i64 {
    guard node_id >= 0 && node_id < db.nodes.len else { return -1; }
    let k = db.nodes[node_id].kind;
    let ak = db.nodes[node_id].array_kind;
    let n = db.nodes[node_id].arr_len;
    if (ak == ArrayKind.Fixed || ak == ArrayKind.StaticCap || k == AstKind.StringLit) && n >= 0 { return n; }
    if k == AstKind.ArrayLit && (db.nodes[node_id].flags & ARRAY_LIT_FLAG_REPEAT) == 0 {
        return count_call_args(db, node_id);
    }
    if k == AstKind.Ident && trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == "[]" { return 0; }
    return -1;
}

// The capacity `k` a value must fit at a destination of type `td`, a
// limited array `T[..k]`, where the value may be longer (value_max_len);
// -1 for another destination, or a value that fits.
fn bounded_fit_cap(db: const CompilerDb&, td: TypeDesc, val: i32) -> i32 {
    guard td.array_kind == ArrayKind.StaticCap && td.static_len >= 0 else { return -1; }
    let n = value_max_len(db, val);
    return if n >= 0 && n <= td.static_len { -1 } else { td.static_len };
}

// The capacity a `let` or `var`'s value must fit, of the type it is
// written with (bounded_fit_cap).
fn let_fit_cap(db: const CompilerDb&, node_id: i32) -> i32 {
    let sp = db.nodes[node_id].aux_span;
    let ann = trim_ascii_ws(text_of(db, sp));
    guard ann.len > 0 && slice_find(text_of(db, db.nodes[node_id].span), ",") < 0 else { return -1; }
    return bounded_fit_cap(db, parse_type_desc(db, ann, sp.file_id), db.nodes[node_id].first);
}

// The capacity a whole assignment's value must fit, of the variable or
// field it assigns (bounded_fit_cap; the type checker records the
// destination's array kind and length on the assignment).
fn assign_fit_cap(db: const CompilerDb&, node_id: i32) -> i32 {
    guard db.nodes[node_id].op_tok == TOK_ASSIGN && (db.nodes[node_id].flags & (ASSIGN_FLAG_INDEX | ASSIGN_FLAG_MULTI)) == 0 else { return -1; }
    let td = TypeDesc { array_kind: db.nodes[node_id].array_kind, static_len: db.nodes[node_id].arr_len, .. };
    return bounded_fit_cap(db, td, db.nodes[node_id].first);
}

// The declared type of the variable `name` of a function, a parameter or a
// `let`/`var` (the first of that name).
fn decl_type_by_name(db: const CompilerDb&, fn_node: i32, name: const u8[:]) -> TypeDesc {
    var cur = fn_node;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        if (k == AstKind.ParamDecl || k == AstKind.LetDecl) && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == name {
            let sp = db.nodes[cur].aux_span;
            return parse_type_desc(db, text_of(db, sp), sp.file_id);
        }
        cur = advance_preorder(db, fn_node, cur);
    }
    return unknown_ty();
}

// A limited array an assignment writes as a whole that hiss cannot check:
// a `T[..]`, whose capacity is the length of the value it was built from,
// or one of several targets (`b, ok = f()`). Marks the skip.
fn check_limited_assign(db: const CompilerDb&, plan: FnPlan&, node_id: i32) -> bool {
    guard db.nodes[node_id].op_tok == TOK_ASSIGN && (db.nodes[node_id].flags & ASSIGN_FLAG_INDEX) == 0 else { return true; }
    let sp = db.nodes[node_id].span;
    if db.nodes[node_id].array_kind == ArrayKind.Bounded {
        mark_skip_callee(plan, "assignment to a limited array of unknown capacity: ", trim_ascii_ws(text_of(db, sp)), sp);
        return false;
    }
    let lhs = text_of(db, sp);
    guard slice_find(lhs, ",") >= 0 else { return true; }
    var at: i64 = 0;
    for step in inc_i64(lhs.len) {
        guard at <= lhs.len else { break; }
        let root, whole, next = next_assign_target(lhs, at);
        if whole && is_bounded_arr_kind(decl_type_by_name(db, plan.fn_node, root).array_kind) {
            mark_skip_callee(plan, "several results assigned to a limited array: ", root, sp);
            return false;
        }
        at = next;
    }
    return true;
}

// The capacity a call's `i`-th argument must fit, bound by value to a
// limited array parameter (bounded_fit_cap).
fn call_arg_fit_cap(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, arg: i32, i: i32) -> i32 {
    let td = call_param_desc(db, st, node_id, i);
    return if td.is_ref { -1 } else { bounded_fit_cap(db, td, arg) };
}

fn call_needs_fit(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    var a = db.nodes[node_id].first;
    var i: i32 = 0;
    for step in db.nodes.len {
        guard a >= 0 && a < db.nodes.len else { break; }
        if call_arg_fit_cap(db, st, node_id, a, i) >= 0 { return true; }
        i = inc_i32(i);
        a = db.nodes[a].next;
    }
    return false;
}

// The capacity a struct literal's field `f` must fit (bounded_fit_cap).
fn lit_field_fit_cap(db: const CompilerDb&, lit: i32, f: i32) -> i32 {
    return bounded_fit_cap(db, lit_field_desc(db, lit, f), db.nodes[f].first);
}

fn lit_needs_fit(db: const CompilerDb&, lit: i32) -> bool {
    var f = db.nodes[lit].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl && lit_field_fit_cap(db, lit, f) >= 0 { return true; }
        f = db.nodes[f].next;
    }
    return false;
}

// The capacity a function's `i`-th result `val` must fit (bounded_fit_cap).
fn result_fit_cap(db: const CompilerDb&, fn_node: i32, i: i32, val: i32) -> i32 {
    return bounded_fit_cap(db, fn_result_desc(db, fn_node, i), val);
}

fn return_needs_fit(db: const CompilerDb&, node_id: i32) -> bool {
    let fn_n = enclosing_fn(db, node_id);
    var v = db.nodes[node_id].first;
    var i: i32 = 0;
    for step in db.nodes.len {
        guard v >= 0 && v < db.nodes.len else { break; }
        if result_fit_cap(db, fn_n, i, v) >= 0 { return true; }
        i = inc_i32(i);
        v = db.nodes[v].next;
    }
    return false;
}

// Whether a value a function with one result gives by its last statement
// (an expression there, or the last statement of a block, or of a branch of
// an `if` or `match`, there) must fit a limited array result.
recursive fn tail_needs_fit(db: const CompilerDb&, fn_node: i32, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.Block || k == AstKind.BlockExpr || k == AstKind.MatchStmt {
        var c = db.nodes[node_id].first;
        var last: i32 = -1;
        for step in db.nodes.len {
            guard c >= 0 && c < db.nodes.len else { break; }
            if k == AstKind.MatchStmt && db.nodes[c].kind == AstKind.MatchArm && tail_needs_fit(db, fn_node, db.nodes[c].first) {
                return true;
            }
            last = c;
            c = db.nodes[c].next;
        }
        return k != AstKind.MatchStmt && tail_needs_fit(db, fn_node, last);
    }
    if k == AstKind.IfStmt {
        let cond_n = db.nodes[node_id].first;
        let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
        return tail_needs_fit(db, fn_node, then_n) || tail_needs_fit(db, fn_node, else_n);
    }
    guard !is_stmt_only_kind(k) else { return false; }
    return result_fit_cap(db, fn_node, 0, node_id) >= 0;
}

// Whether values of a struct are of variable size (goose_spec.md §3.8,
// §4.1): a field is a growable or variable-size array, a reference, or
// such a struct. A slice is a fixed-size view: a struct holding one is
// copied.
recursive fn struct_is_nonfixed(db: const CompilerDb&, sym_id: i32, depth: i32) -> bool {
    guard depth < 16 && sym_id >= 0 && sym_id < db.symbols.len else { return false; }
    let node_id = db.symbols[sym_id].decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    var f = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl {
            let ftd = parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
            let ak = ftd.array_kind;
            if ftd.is_ref || ak == ArrayKind.Grow || ak == ArrayKind.GrowShrink || ak == ArrayKind.Var {
                return true;
            }
            if ftd.kind == TyKind.Struct && struct_is_nonfixed(db, ftd.sym_id, inc_i32(depth)) { return true; }
        }
        f = db.nodes[f].next;
    }
    return false;
}

// A variable-size value (goose_spec.md §4.1): a growable or variable-size
// array, or a struct holding one.
fn node_is_nonfixed(db: const CompilerDb&, node_id: i32) -> bool {
    let ak = db.nodes[node_id].array_kind;
    if ak == ArrayKind.Grow || ak == ArrayKind.GrowShrink || ak == ArrayKind.Var { return true; }
    let tk = db.nodes[node_id].ty_kind;
    if tk == TyKind.GrowVec || tk == TyKind.GrowShrinkVec { return true; }
    return tk == TyKind.Struct && struct_is_nonfixed(db, db.nodes[node_id].ty_sym, 0);
}

// A `let` or `var` that names another variable's storage (goose_spec.md
// §4.1), which hiss writes as a copy:
// - a view: a slice of an array, or a copy of a slice variable or field; a
//   write into its elements reaches the array (assigning it another slice
//   does not). An element assigned through a slice expression's binding is
//   refused already, as a field or index assignment (sema/types.goose).
// - a reference: taken with `&`, or a variable-size variable, field or
//   element bound without a written type; every write reaches the original.
fn check_reference_binding(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let rhs = db.nodes[node_id].first;
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    guard rhs >= 0 && rhs < db.nodes.len && slice_find(name, ",") < 0 else { return true; }
    let rk = db.nodes[rhs].kind;
    let is_place = rk == AstKind.Ident || rk == AstKind.FieldExpr || rk == AstKind.IndexExpr;
    let is_slice_copy = is_place && db.nodes[rhs].array_kind == ArrayKind.Slice;
    let is_addr = rk == AstKind.UnaryExpr && db.nodes[rhs].op_tok == TOK_AMP;
    let has_ann = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span)).len > 0;
    let is_ref = is_addr || (!has_ann && is_place && node_is_nonfixed(db, rhs));
    let assigns = if is_ref { WRITES_ANY_ASSIGN } else if is_slice_copy { WRITES_INTO } else { WRITES_NO_ASSIGN };
    guard is_ref || is_slice_copy || rk == AstKind.SliceExpr else { return true; }
    guard subtree_writes_root(db, st, plan.body_node, name, assigns) else { return true; }
    mark_skip_callee(plan, "write through reference binding ", name, db.nodes[node_id].span);
    return false;
}

// A `for &x` loop whose body writes `x` writes the element back; that needs
// a variable or field path to iterate, not an element, a slice or a call's
// result.
fn check_for_ref_target(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let binder = for_ref_binder(db, node_id);
    guard binder.len > 0 && (db.nodes[node_id].flags & FOR_FLAG_ELEM) != 0 else { return true; }
    let iter_n = db.nodes[node_id].first;
    let body_n = if iter_n >= 0 { db.nodes[iter_n].next } else { -1 };
    guard field_path_root(db, iter_n) < 0 && subtree_writes_root(db, st, body_n, binder, WRITES_ANY_ASSIGN) else { return true; }
    mark_skip_callee(plan, "write through for &x binder over a value that is not a variable: ", binder, db.nodes[node_id].span);
    return false;
}

fn check_let_constraint(db: const CompilerDb&, st: AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let sp = db.nodes[node_id].span;
    if db.nodes[node_id].op_tok == TOK_REBIND {
        mark_skip(plan, "reference rebind .=", sp);
        return false;
    }
    let ann = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
    if ann.len > 0 {
        let td = parse_type_desc(db, ann, db.nodes[node_id].aux_span.file_id);
        if is_float_ty(td.kind) || is_float_ty(td.elem_kind) { plan.has_float = true; }
        if !is_supported_value_ty(db, td, 0) {
            var why: u8[..256] = [];
            type_reason(db, "local type", ann, db.nodes[node_id].aux_span.file_id, td, why);
            mark_skip(plan, why[..], sp);
            return false;
        }
        record_used_type(db, st, td, 0);
    }
    // Without a written type, a variant literal makes a local of its variant type.
    let rhs = db.nodes[node_id].first;
    if rhs < 0 && ann.len == 0 {
        mark_skip_callee(plan, "local without a type or a value: ", text_of(db, sp), sp);
        return false;
    }
    let variant_local = ann.len == 0 && rhs >= 0 && db.nodes[rhs].kind == AstKind.StructLit && variant_lit_sym(db, rhs) >= 0;
    if variant_local {
        mark_skip_callee(plan, "local of a variant type: ", text_of(db, db.nodes[rhs].span), sp);
        return false;
    }
    if db.nodes[node_id].ty_kind == TyKind.Unsupported {
        mark_skip_callee(plan, "local of a type hiss does not translate: ", text_of(db, sp), sp);
        return false;
    }
    if let_fit_cap(db, node_id) >= 0 { plan.may_abort = true; }
    return check_reference_binding(db, st, plan, node_id);
}

// A value Lean's and Hiss's operators on numbers take: an integer, an
// untyped integer constant, a float.
fn is_number_ty(k: TyKind) -> bool {
    return is_int_or_lit(k) || is_float_ty(k);
}

fn operand_ty(db: const CompilerDb&, node_id: i32) -> TyKind {
    return if node_id >= 0 && node_id < db.nodes.len { db.nodes[node_id].ty_kind } else { TyKind.Unknown };
}

// Why hiss does not write a unary operator, or "": `-` and `~` on a value
// that is no number (elementwise on an array or a struct, goose_spec.md
// §6.1), `!` on one that is no bool, and under --mode debug a `-` on a
// value whose signedness the sema did not infer, which decides the check.
// `&x` reads `x` (a copy: check_reference_binding refuses writes through).
fn unary_problem(db: const CompilerDb&, node_id: i32, debug: bool) -> const u8[:] {
    let op = db.nodes[node_id].op_tok;
    let ta = operand_ty(db, db.nodes[node_id].first);
    if op == TOK_AMP || ta == TyKind.Unknown && !(debug && op == TOK_MINUS) { return ""; }
    if op == TOK_BANG { return if ta == TyKind.Bool { "" } else { "operator on a value hiss does not take for a bool: " }; }
    if ta == TyKind.Unknown { return "operator on a value of a type hiss does not infer: "; }
    let ok = if op == TOK_TILDE { is_int_or_lit(ta) } else { is_number_ty(ta) };
    return if ok { "" } else { "operator on a value hiss does not take for a number: " };
}

// Why hiss does not write a binary operator, or "": arithmetic, a bitwise
// operator, a shift or an ordering on a value that is no number
// (elementwise on arrays and structs, goose_spec.md §6.1); `&&` and `||` on
// one that is no bool; `/`, `%` and shifts, which it writes for integers or
// floats, and under --mode debug checked arithmetic, on a value whose type
// the sema did not infer. Equality takes any type Lean compares.
fn binary_problem(db: const CompilerDb&, node_id: i32, debug: bool) -> const u8[:] {
    let op = db.nodes[node_id].op_tok;
    let a = db.nodes[node_id].first;
    let ta = operand_ty(db, a);
    let tb = operand_ty(db, if a >= 0 { db.nodes[a].next } else { -1 });
    if op == TOK_EQ || op == TOK_NE || op == TOK_REF_EQ || op == TOK_REF_NE { return ""; }
    if op == TOK_ANDAND || op == TOK_OROR {
        let ok = (ta == TyKind.Bool || ta == TyKind.Unknown) && (tb == TyKind.Bool || tb == TyKind.Unknown);
        return if ok { "" } else { "operator on a value hiss does not take for a bool: " };
    }
    let bitwise = op == TOK_AMP || op == TOK_PIPE || op == TOK_CARET;
    let ok_a = ta == TyKind.Unknown || is_number_ty(ta) || (bitwise && ta == TyKind.Bool);
    let ok_b = tb == TyKind.Unknown || is_number_ty(tb) || (bitwise && tb == TyKind.Bool);
    guard ok_a && ok_b else { return "operator on a value hiss does not take for a number: "; }
    guard ta == TyKind.Unknown || tb == TyKind.Unknown else { return ""; }
    let by_type = op == TOK_DIV || op == TOK_MOD || op == TOK_SHL || op == TOK_SHR;
    let checked = debug && (op == TOK_PLUS || op == TOK_MINUS || op == TOK_MUL);
    return if by_type || checked { "operator on a value of a type hiss does not infer: " } else { "" };
}

// Why hiss does not write a cast, or "": a value that is no number (a
// bool, an enum) or of a type the sema did not infer, which Hiss.cast,
// intToFloat and floatToInt, chosen by its type, would take for an integer.
fn cast_problem(db: const CompilerDb&, node_id: i32) -> const u8[:] {
    let ta = operand_ty(db, db.nodes[node_id].first);
    if is_number_ty(ta) { return ""; }
    return if ta == TyKind.Unknown { "cast of a value of a type hiss does not infer: " } else { "cast of a value hiss does not take for a number: " };
}

fn mark_skip_quoted(db: const CompilerDb&, plan: FnPlan&, what: const u8[:], node_id: i32) {
    var why: u8[..256] = [];
    reason_push(why, what);
    push_quote(why, text_of(db, db.nodes[node_id].span));
    mark_skip(plan, why[..], db.nodes[node_id].span);
}

fn check_op_constraint(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    let sp = db.nodes[node_id].span;
    if k == AstKind.CastExpr {
        let td = parse_type_desc(db, text_of(db, db.nodes[node_id].aux_span), db.nodes[node_id].aux_span.file_id);
        if !is_scalar_ty_kind(td.kind) {
            mark_skip(plan, "cast target", sp);
            return false;
        }
        let problem = cast_problem(db, node_id);
        if problem.len > 0 { mark_skip_quoted(db, plan, problem, node_id); return false; }
        if st.debug_mode && db.nodes[node_id].cast_mode == CastMode.CheckedAs && !is_float_ty(td.kind) {
            plan.may_abort = true;
        }
    } else if k == AstKind.BinaryExpr {
        let op = db.nodes[node_id].op_tok;
        if !is_supported_bin_op(op) { mark_skip(plan, "binary operator", sp); return false; }
        if db.nodes[node_id].ty_kind == TyKind.Unsupported { mark_skip(plan, "incompatible binary operand types", sp); return false; }
        let problem = binary_problem(db, node_id, st.debug_mode);
        if problem.len > 0 { mark_skip_quoted(db, plan, problem, node_id); return false; }
        if (op == TOK_DIV || op == TOK_MOD) && !is_float_ty(db.nodes[node_id].ty_kind) { plan.may_abort = true; }
        if st.debug_mode && is_debug_checked_bin(op, db.nodes[node_id].ty_kind) { plan.may_abort = true; }
    } else if k == AstKind.UnaryExpr {
        if db.nodes[node_id].ty_kind == TyKind.Unsupported { mark_skip(plan, "unary operand type", sp); return false; }
        let problem = unary_problem(db, node_id, st.debug_mode);
        if problem.len > 0 { mark_skip_quoted(db, plan, problem, node_id); return false; }
        if db.nodes[node_id].op_tok == TOK_MINUS && st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
            plan.may_abort = true;
        }
    }
    return true;
}

fn check_ident_constraint(db: const CompilerDb&, st: AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let sp = db.nodes[node_id].span;
    let txt = trim_ascii_ws(text_of(db, sp));
    if txt.len > 0 && txt[0] == '"' { return true; }
    if slice_starts_with(txt, "default<") && slice_ends_with(txt, ">()") {
        let dt = db.nodes[node_id].ty_kind;
        if dt == TyKind.Unknown || dt == TyKind.Unsupported {
            mark_skip(plan, "default<T>() type", sp);
            return false;
        }
        let tsp = db.nodes[node_id].aux_span;
        if !default_value_is_exact(db, parse_type_desc(db, text_of(db, tsp), tsp.file_id), 0) {
            mark_skip_callee(plan, "default value of ", trim_ascii_ws(text_of(db, tsp)), sp);
            return false;
        }
        return true;
    }
    let sym = find_symbol_in_file(db, sp.file_id, txt);
    if sym < 0 && slice_find(txt, "::") >= 0 && slice_find(txt, ".") < 0 {
        mark_skip_callee(plan, "unresolved qualified symbol ", txt, sp);
        return false;
    }
    // A name that no scope, namespace or file resolves (the HIR pass left
    // ref_sym unset): a constant of a module that was not loaded, say, which
    // the emitted Lean would not know either. Not in a monomorphized copy,
    // whose names the HIR pass did not see.
    if !plan.is_mono && sym < 0 && db.nodes[node_id].ref_sym < 0 && slice_find(txt, ".") < 0 {
        let what = if is_name_text(txt) { "unknown identifier " } else { "construct hiss does not parse: " };
        mark_skip_callee(plan, what, txt, sp);
        return false;
    }
    if sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym {
        if db.symbols[sym].is_var {
            mark_skip_callee(plan, "global mutable variable ", txt, sp);
            return false;
        }
        if !const_is_declared(db, sym) {
            mark_skip_const(db, st, plan, sym, txt, sp);
            return false;
        }
    }
    record_ident_const(db, st, sp.file_id, txt);
    return true;
}

// A use of a constant hiss does not declare: "constant ORIGIN: <why not>"
// (const_problem), as a use of a struct it does not declare names the field.
fn mark_skip_const(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, sym: i32, name: const u8[:], sp: Span) {
    var stack: i32[..32] = [];
    var inner: u8[..256] = [];
    let _, _ = const_problem(db, sym, st.debug_mode, stack, inner);
    var why: u8[..256] = [];
    reason_push(why, "constant ");
    let _ = push_one_line(why, name);
    reason_push(why, ": ");
    reason_push(why, inner[..]);
    mark_skip(plan, why[..], sp);
}

recursive fn subtree_has_return(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if db.nodes[node_id].kind == AstKind.ReturnStmt { return true; }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_has_return(db, child) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// Where an `if` expression may have a branch that returns: a `let` or `var`
// initializer (write_let_stmt writes the `if` as a statement) or the whole
// value of a `return`, through `else if` chains. Elsewhere it is lowered as
// an operand, and the branch's return would be taken for the `if`'s value:
// `1 + (if ok { return 9; } else { s[0] })` gave 10, where Goose returns 9.
fn if_return_is_handled(db: const CompilerDb&, node_id: i32) -> bool {
    var cur = node_id;
    for step in db.nodes.len {
        let p = db.nodes[cur].parent;
        guard p >= 0 && p < db.nodes.len else { return false; }
        let pk = db.nodes[p].kind;
        if pk == AstKind.LetDecl { return db.nodes[p].first == cur; }
        if pk == AstKind.ReturnStmt { return db.nodes[p].first == cur && db.nodes[cur].next < 0; }
        guard pk == AstKind.IfExpr && db.nodes[p].first != cur else { return false; }
        cur = p;
    }
    return false;
}

fn check_if_expr_return(plan: FnPlan&, db: const CompilerDb&, node_id: i32) -> bool {
    let cond_n = db.nodes[node_id].first;
    let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
    guard subtree_has_return(db, then_n) || subtree_has_return(db, else_n) else { return true; }
    guard if_return_is_handled(db, node_id) else {
        mark_skip(plan, "return inside an if expression", db.nodes[node_id].span);
        return false;
    }
    return true;
}

fn check_node_constraints(db: const CompilerDb&, st: AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    let sp = db.nodes[node_id].span;
    if !check_operand_views(db, st, plan, node_id) { return false; }
    if k == AstKind.IfExpr && !check_if_expr_return(plan, db, node_id) { return false; }
    if k == AstKind.ReturnStmt && (db.nodes[node_id].flags & RET_FLAG_FROM) != 0 {
        mark_skip(plan, "return ... from target", sp);
        return false;
    }
    if k == AstKind.ReturnStmt && return_needs_fit(db, node_id) { plan.may_abort = true; }
    if node_id == plan.body_node && plan.ret_count == 1 && tail_needs_fit(db, plan.fn_node, node_id) { plan.may_abort = true; }
    if k == AstKind.FloatLit || is_float_ty(db.nodes[node_id].ty_kind) { plan.has_float = true; }
    if k == AstKind.StringLit { return true; }
    if k == AstKind.LetDecl { return check_let_constraint(db, st, plan, node_id); }
    if k == AstKind.AssignStmt { return check_assign_stmt(db, st, plan, node_id); }
    if k == AstKind.ForStmt && !check_for_ref_target(db, st, plan, node_id) { return false; }
    if k == AstKind.IndexExpr || k == AstKind.SliceExpr {
        let base = db.nodes[node_id].first;
        if base < 0 || !is_slice_or_buf_ty(db.nodes[base].ty_kind) {
            mark_skip_not_array(db, plan, if k == AstKind.SliceExpr { "slice " } else { "index " }, base, sp);
            return false;
        }
        plan.may_abort = true;
        return true;
    }
    if k == AstKind.CastExpr || k == AstKind.BinaryExpr || k == AstKind.UnaryExpr {
        return check_op_constraint(db, st, plan, node_id);
    }
    if k == AstKind.MatchArm {
        return check_arm_const_construct(db, plan, node_id) && check_arm_binder(db, plan, node_id) && check_match_arm_consts(db, st, plan, node_id);
    }
    if k == AstKind.Ident { return check_ident_constraint(db, st, plan, node_id); }
    if k == AstKind.StructLit { return check_struct_lit_constraint(db, st, plan, node_id); }
    return true;
}

// A struct or variant literal: of a supported type, and leaving Lean no
// field to fill wrongly (lit_left_out_field).
fn check_struct_lit_constraint(db: const CompilerDb&, st: AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let sp = db.nodes[node_id].span;
    var why: u8[..256] = [];
    if struct_lit_problem(db, node_id, why) {
        mark_skip(plan, why[..], sp);
        return false;
    }
    let sym = find_symbol_in_file(db, sp.file_id, trim_ascii_ws(text_of(db, sp)));
    let lf = lit_left_out_field(db, node_id);
    if lf >= 0 {
        var why: u8[..256] = [];
        push_left_out_field(db, node_id, lf, why);
        mark_skip(plan, why[..], sp);
        return false;
    }
    let vsym = variant_lit_sym(db, node_id);
    if vsym >= 0 {
        record_used_type(db, st, TypeDesc { kind: TyKind.Enum, sym_id: db.symbols[vsym].ty_sym, .. }, 0);
    }
    record_used_type(db, st, TypeDesc { kind: TyKind.Struct, sym_id: sym, .. }, 0);
    if lit_needs_fit(db, node_id) { plan.may_abort = true; }
    return true;
}

// Whether a comma-separated binder list (`a, b`, `&x, i`) names `name`.
fn list_names(raw: const u8[:], name: const u8[:]) -> bool {
    var rest = raw;
    for step in inc_i64(raw.len) {
        let part, tail, has_comma = split_at_str(rest, ",");
        var b = trim_ascii_ws(part);
        if b.len > 0 && b[0] == '&' { b = trim_ascii_ws(b[1..]); }
        if b == name { return true; }
        if !has_comma { return false; }
        rest = tail;
    }
    return false;
}

fn chain_names(db: const CompilerDb&, start: i32, count: i32, name: const u8[:]) -> bool {
    var b = start;
    for step in count {
        guard b >= 0 && b < db.nodes.len else { break; }
        if trim_ascii_ws(text_of(db, db.nodes[b].span)) == name { return true; }
        b = db.nodes[b].next;
    }
    return false;
}

// Whether a function binds `name` anywhere: a parameter, a `let` or `var`, a
// `for` binder or a match binder, in nested blocks and functions too.
recursive fn subtree_binds_name(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let n = db.nodes[node_id];
    let k = n.kind;
    if k == AstKind.ParamDecl && trim_ascii_ws(text_of(db, n.span)) == name { return true; }
    if k == AstKind.LetDecl || k == AstKind.ForStmt || k == AstKind.TrailingBlock {
        if list_names(text_of(db, n.span), name) || chain_names(db, n.extra_start, n.extra_count, name) { return true; }
    }
    if k == AstKind.MatchArm && n.extra_count > 0 && subtree_binds_name(db, n.extra_start, name) { return true; }
    if (k == AstKind.PatVariant || k == AstKind.PatOr) && n.aux_span.len > 0 && trim_ascii_ws(text_of(db, n.aux_span)) == name {
        return true;
    }
    var child = n.first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_binds_name(db, child, name) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// A name in a default, looked up where the function is declared: none may
// be one that a local of the caller binds, which would capture it.
fn default_name_is_free(db: const CompilerDb&, caller: i32, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    let a = db.nodes[node_id].first;
    if k == AstKind.FieldExpr {
        guard a >= 0 && db.nodes[a].kind == AstKind.Ident && is_enum_or_variant_ty(db.nodes[node_id].ty_kind) else { return false; }
        return !subtree_binds_name(db, caller, strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[a].span))));
    }
    let txt = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    guard txt.len > 0 && !slice_starts_with(txt, "default<") else { return false; }
    return txt[0] == '"' || !subtree_binds_name(db, caller, strip_ns_prefix(txt));
}

// An operator or cast that cannot abort, in the mode translated.
fn default_op_is_pure(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    let op = db.nodes[node_id].op_tok;
    let tk = db.nodes[node_id].ty_kind;
    if k == AstKind.UnaryExpr { return !(st.debug_mode && is_signed_ty(tk) && op == TOK_MINUS); }
    if k == AstKind.CastExpr { return !(st.debug_mode && db.nodes[node_id].cast_mode == CastMode.CheckedAs); }
    guard k == AstKind.BinaryExpr && op != TOK_DIV && op != TOK_MOD else { return false; }
    return !(st.debug_mode && is_debug_checked_bin(op, tk));
}

// A default hiss writes at the call (goose_spec.md §7.1): a literal, a named
// constant, an enum variant, and operators and casts over them that cannot
// abort, so that it goes inline into any argument position.
recursive fn left_out_default_is_simple(db: const CompilerDb&, st: const AnalysisState&, caller: i32, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if is_literal_kind(k) { return true; }
    if k == AstKind.Ident || k == AstKind.FieldExpr { return default_name_is_free(db, caller, node_id); }
    guard default_op_is_pure(db, st, node_id) else { return false; }
    let a = db.nodes[node_id].first;
    guard left_out_default_is_simple(db, st, caller, a) else { return false; }
    return k != AstKind.BinaryExpr || left_out_default_is_simple(db, st, caller, db.nodes[a].next);
}

// The parameters a call leaves to their defaults (goose_spec.md §7.1) are
// written at the call: each default must be one hiss writes inline, and
// passes the caller's checks, which also record the constants it names (in
// the declaring file's namespace, as the default's own spans have it).
recursive fn walk_left_out_defaults(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, node_id: i32) {
    guard !st.plans[plan_idx].skipped else { return; }
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    guard name != "assert" && !(db.nodes[node_id].kind == AstKind.UfcsCallExpr && is_buf_ufcs_name(name)) else { return; }
    let pidx = find_plan_by_node(db, st, node_id);
    guard pidx >= 0 && pidx < st.plans.len && !is_builtin_extern_callee(db, st, node_id, pidx) else { return; }
    let fn_node = st.plans[pidx].fn_node;
    let argc = count_call_args(db, node_id);
    let sp = db.nodes[node_id].span;
    if argc < count_required_params(db, fn_node) {
        mark_skip_callee(st.plans[plan_idx], "too few arguments in a call to ", name, sp);
        return;
    }
    let caller = st.plans[plan_idx].fn_node;
    var p = db.nodes[fn_node].first;
    var i: i32 = 0;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len else { break; }
        if db.nodes[p].kind == AstKind.ParamDecl {
            let def_n = db.nodes[p].first;
            if i >= argc {
                let ptd = parse_type_desc(db, text_of(db, db.nodes[p].aux_span), db.nodes[p].aux_span.file_id);
                if is_mut_ref_param(ptd) || !left_out_default_is_simple(db, st, caller, def_n) {
                    mark_skip_callee(st.plans[plan_idx], "default argument ", trim_ascii_ws(text_of(db, db.nodes[p].span)), sp);
                    return;
                }
                walk_body_node(db, st, plan_idx, def_n);
            }
            i = inc_i32(i);
        }
        p = db.nodes[p].next;
    }
}

recursive fn walk_body_node(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, node_id: i32) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    guard !st.plans[plan_idx].skipped else { return; }
    if check_unsupported_kind(db, st.plans[plan_idx], node_id) { return; }
    if !check_node_constraints(db, st, st.plans[plan_idx], node_id) { return; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        check_call_node(db, st, plan_idx, node_id);
        walk_left_out_defaults(db, st, plan_idx, node_id);
    }
    if k == AstKind.FieldExpr && is_enum_or_variant_ty(db.nodes[node_id].ty_kind) {
        record_used_type(db, st, TypeDesc { kind: db.nodes[node_id].ty_kind, sym_id: db.nodes[node_id].ty_sym, .. }, 0);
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
            let tsp = db.nodes[child].aux_span;
            record_used_type(db, st, parse_type_desc(db, text_of(db, tsp), tsp.file_id), 0);
        }
        child = db.nodes[child].next;
    }
    let rsp = db.nodes[fn_node].aux_span;
    let raw = trim_ascii_ws(text_of(db, rsp));
    if raw.len == 0 || raw == "void" { return; }
    var rest = raw;
    for step in inc_i64(raw.len) {
        let part, tail, has_comma = split_top_type_comma(rest);
        record_used_type(db, st, parse_type_desc(db, part, rsp.file_id), 0);
        if !has_comma { break; }
        rest = tail;
    }
}

fn i32_in_slice(arr: const i32[:], val: i32) -> bool {
    for x in arr {
        if x == val { return true; }
    }
    return false;
}

fn push_fn_plan(db: const CompilerDb&, st: AnalysisState&, mono_nodes: const i32[:], fi: i32, cur: i32) {
    let fn_sym = db.nodes[cur].ref_sym;
    let plan_idx = st.plans.len as i32;
    let is_m = i32_in_slice(mono_nodes, cur);
    var mname: u8[..128] = [];
    if is_m { copy_bounded_str(mname, trim_ascii_ws(text_of(db, db.nodes[cur].span))); }
    st.plans.push(FnPlan {
        fn_node:   cur,
        fn_sym:    fn_sym,
        file_id:   fi,
        selected:  db.files[fi].is_target,
        mono_name: mname,
        is_mono:   is_m,
        ..
    });
    if fn_sym >= 0 && fn_sym < st.sym_to_plan.len && st.sym_to_plan[fn_sym] < 0 {
        st.sym_to_plan[fn_sym] = plan_idx;
    }
}

// A plan for every function, those of an `extern "lib" { ... }` block too,
// which are declared opaque, or skipped, as one declared alone is.
fn collect_target_fns(db: const CompilerDb&, st: AnalysisState&, mono_nodes: const i32[:]) {
    st.sym_to_plan.clear();
    for s in db.symbols.len { st.sym_to_plan.push(-1); }
    for fi in db.files.len {
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            if db.nodes[cur].kind == AstKind.FnDecl { push_fn_plan(db, st, mono_nodes, fi as i32, cur); }
            if db.nodes[cur].kind == AstKind.ExternBlock {
                var ef = db.nodes[cur].first;
                for estep in db.nodes.len {
                    guard ef >= 0 && ef < db.nodes.len else { break; }
                    if db.nodes[ef].kind == AstKind.FnDecl { push_fn_plan(db, st, mono_nodes, fi as i32, ef); }
                    ef = db.nodes[ef].next;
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

fn fn_param_types_equal(db: const CompilerDb&, fn_a: i32, fn_b: i32) -> bool {
    var pa = db.nodes[fn_a].first;
    var pb = db.nodes[fn_b].first;
    for step in db.nodes.len {
        let ha = pa >= 0 && pa < db.nodes.len && db.nodes[pa].kind == AstKind.ParamDecl;
        let hb = pb >= 0 && pb < db.nodes.len && db.nodes[pb].kind == AstKind.ParamDecl;
        if !ha && !hb { return true; }
        if ha != hb { return false; }
        let ta = parse_type_desc(db, text_of(db, db.nodes[pa].aux_span), db.nodes[pa].aux_span.file_id);
        let tb = parse_type_desc(db, text_of(db, db.nodes[pb].aux_span), db.nodes[pb].aux_span.file_id);
        if ta.kind != tb.kind || ta.sym_id != tb.sym_id || ta.elem_kind != tb.elem_kind || ta.array_kind != tb.array_kind || ta.static_len != tb.static_len {
            return false;
        }
        pa = db.nodes[pa].next;
        pb = db.nodes[pb].next;
    }
    return true;
}

fn append_type_mangle(out: u8[..128]&, db: const CompilerDb&, td: TypeDesc) {
    let tag = if td.kind == TyKind.Struct || is_enum_or_variant_ty(td.kind) {
        if td.sym_id >= 0 && td.sym_id < db.symbols.len { trim_ascii_ws(text_of(db, db.symbols[td.sym_id].name_span)) } else { "t" }
    } else if td.kind == TyKind.ByteSlice {
        "u8s"
    } else if td.kind == TyKind.ByteBuf {
        "u8b"
    } else if td.kind == TyKind.I8 {
        "i8"
    } else if td.kind == TyKind.I16 {
        "i16"
    } else if td.kind == TyKind.I32 {
        "i32"
    } else if td.kind == TyKind.I64 {
        "i64"
    } else if td.kind == TyKind.U8 {
        "u8"
    } else if td.kind == TyKind.U16 {
        "u16"
    } else if td.kind == TyKind.U32 {
        "u32"
    } else if td.kind == TyKind.U64 {
        "u64"
    } else if td.kind == TyKind.F32 {
        "f32"
    } else if td.kind == TyKind.F64 {
        "f64"
    } else if td.kind == TyKind.Bool {
        "bool"
    } else {
        "x"
    };
    for b in tag {
        if out.len < out.cap {
            out.push(if (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') { b } else { '_' });
        }
    }
}

fn set_overload_mono_name(db: const CompilerDb&, plan: FnPlan&) {
    if plan.mono_name.len > 0 { return; }
    let base = strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[plan.fn_node].span)));
    var buf: u8[..128] = [];
    copy_bounded_str(buf, base);
    if buf.len < buf.cap { buf.push('_'); }
    if buf.len < buf.cap { buf.push('_'); }
    var p = db.nodes[plan.fn_node].first;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        let td = parse_type_desc(db, text_of(db, db.nodes[p].aux_span), db.nodes[p].aux_span.file_id);
        append_type_mangle(buf, db, td);
        if buf.len < buf.cap { buf.push('_'); }
        p = db.nodes[p].next;
    }
    if buf.len > 0 && buf[dec_i64(buf.len)] == '_' { buf.pop(); }
    copy_bounded_str(plan.mono_name, buf[..]);
}

fn plan_matches_type_overload(
    db:  const CompilerDb&,
    st:  const AnalysisState&,
    i:   i64,
    j:   i64,
    ni:  const u8[:],
    nsi: const u8[:],
    ai:  i32,
) -> bool {
    guard j >= 0 && j != i && j < st.plans.len else { return false; }
    let n_i = st.plans[i].fn_node;
    let n_j = st.plans[j].fn_node;
    guard trim_ascii_ws(text_of(db, db.nodes[n_j].span)) == ni else { return false; }
    guard effective_fn_ns(db, n_j, st.plans[j].file_id) == nsi else { return false; }
    return count_fn_params(db, n_j) == ai && !fn_param_types_equal(db, n_i, n_j);
}

fn chain_has_type_overload(
    db:   const CompilerDb&,
    st:   const AnalysisState&,
    i:    i64,
    head: i32,
    ni:   const u8[:],
    nsi:  const u8[:],
    ai:   i32,
) -> bool {
    var cur = head;
    if db.symbols[cur].next_overload < 0 { return false; }
    for step in db.symbols.len {
        guard cur >= 0 && cur < db.symbols.len else { break; }
        if cur < st.sym_to_plan.len {
            let j: i64 = st.sym_to_plan[cur];
            if plan_matches_type_overload(db, st, i, j, ni, nsi, ai) { return true; }
        }
        let nxt = db.symbols[cur].next_overload;
        if nxt <= cur { break; }
        cur = nxt;
    }
    return false;
}

// Same-arity overloads that differ in their parameter types: named by
// those types, and resolved by them at each call (find_plan_by_node).
// Before the calls are checked, so that the checks resolve them as the
// emitter does.
fn mark_type_overloads(db: const CompilerDb&, st: AnalysisState&) {
    for i in st.plans.len {
        let n_i = st.plans[i].fn_node;
        let ni = trim_ascii_ws(text_of(db, db.nodes[n_i].span));
        let nsi = effective_fn_ns(db, n_i, st.plans[i].file_id);
        let ai = count_fn_params(db, n_i);
        let e = db.sym_index.get(hash(ni));
        var has_ovl = false;
        if e != null {
            let head: i32 = e;
            if head >= 0 {
                has_ovl = chain_has_type_overload(db, st, i, head, ni, nsi, ai);
            } else if head == SYM_IDX_COLLISION {
                for j in st.plans.len {
                    if plan_matches_type_overload(db, st, i, j, ni, nsi, ai) {
                        has_ovl = true;
                        break;
                    }
                }
            }
        }
        if has_ovl {
            set_overload_mono_name(db, st.plans[i]);
            st.plans[i].mangle_types = true;
        }
    }
}

// Whether the call names same-arity overloads (mangle_types) of its arity
// in its namespace (or any namespace if unqualified): find_plan_by_node found
// none it matches, or several.
fn calls_type_overload(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    let raw_name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let fid = db.nodes[node_id].span.file_id;
    var resolved: u8[>..] = [];
    let name = if resolve_ns_alias_dyn(db, fid, raw_name, resolved) { resolved[..] } else { raw_name };
    let has_ns = slice_find(name, "::") >= 0;
    let bare = strip_ns_prefix(name);
    let want_ns = if has_ns {
        trim_ascii_ws(name[..slice_find(name, "::")])
    } else if fid >= 0 && fid < db.files.len {
        trim_ascii_ws(text_of(db, db.files[fid].ns_span))
    } else {
        ""
    };
    let argc = count_call_args(db, node_id);
    for i in st.plans.len {
        if !st.plans[i].mangle_types { continue; }
        let p_node = st.plans[i].fn_node;
        guard trim_ascii_ws(text_of(db, db.nodes[p_node].span)) == bare && fn_accepts_argc(db, p_node, argc) else {
            continue;
        }
        let pns = effective_fn_ns(db, p_node, st.plans[i].file_id);
        let same_ns = if has_ns { pns == want_ns } else { pns == want_ns || pns.len == 0 };
        if same_ns || !has_ns { return true; }
    }
    return false;
}

fn mark_overloads(db: const CompilerDb&, st: AnalysisState&) {
    for i in st.plans.len {
        if !st.plans[i].selected { continue; }
        let n_i = st.plans[i].fn_node;
        let ni = trim_ascii_ws(text_of(db, db.nodes[n_i].span));
        let nsi = effective_fn_ns(db, n_i, st.plans[i].file_id);
        let ai = count_fn_params(db, n_i);
        for j in st.plans.len {
            if i == j || !st.plans[j].selected { continue; }
            let n_j = st.plans[j].fn_node;
            let nj = trim_ascii_ws(text_of(db, db.nodes[n_j].span));
            let nsj = effective_fn_ns(db, n_j, st.plans[j].file_id);
            if ni == nj && nsi == nsj {
                if ai == count_fn_params(db, n_j) {
                    if fn_param_types_equal(db, n_i, n_j) {
                        mark_skip(st.plans[i], "overload", db.nodes[n_i].span);
                    } else {
                        set_overload_mono_name(db, st.plans[i]);
                        st.plans[i].mangle_types = true;
                    }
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

recursive fn dfs_cycle(db: const CompilerDb&, st: AnalysisState&, idx: i32, stack: i32[>..<]&) {
    let vs = st.plans[idx].visit_state;
    if vs == 2 || !st.plans[idx].selected || st.plans[idx].skipped { return; }
    st.plans[idx].visit_state = 1;
    stack.push(idx);
    let c_start = st.plans[idx].callee_start;
    let c_count = st.plans[idx].callee_count;
    for k in c_count {
        let target = st.callees[add_i32(c_start, k)];
        if target < 0 || target >= st.plans.len { continue; }
        if st.plans[target].visit_state == 1 {
            var pos: i64 = -1;
            for si in stack.len {
                if stack[si] == target { pos = si; break; }
            }
            var has_rec_kw = st.plans[target].is_recursive || st.plans[idx].is_recursive;
            if pos >= 0 {
                for si in sub_i64(stack.len, pos) {
                    if st.plans[stack[add_i64(pos, si)]].is_recursive { has_rec_kw = true; }
                }
            }
            if !has_rec_kw {
                if pos >= 0 {
                    for si in sub_i64(stack.len, pos) {
                        let m = stack[add_i64(pos, si)];
                        mark_skip(st.plans[m], "recursion or call cycle", db.nodes[st.plans[m].fn_node].span);
                    }
                } else {
                    mark_skip(st.plans[idx], "recursion or call cycle", db.nodes[st.plans[idx].fn_node].span);
                    mark_skip(st.plans[target], "recursion or call cycle", db.nodes[st.plans[target].fn_node].span);
                }
            } else if pos >= 0 {
                for si in sub_i64(stack.len, pos) {
                    st.plans[stack[add_i64(pos, si)]].is_recursive = true;
                }
            }
        } else if st.plans[target].visit_state == 0 {
            dfs_cycle(db, st, target, stack);
        }
    }
    stack.pop();
    st.plans[idx].visit_state = 2;
}

// A caller of an extern fn skipped for its effects: --io is what it needs.
fn mark_skip_effects_caller(plan: FnPlan&, name: const u8[:], sp: Span) {
    var buf: u8[..256] = [];
    reason_push(buf, "calls extern fn ");
    let _ = push_one_line(buf, name);
    reason_push(buf, ", which has effects (use --io)");
    mark_skip(plan, buf[..], sp);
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
                let sp = db.nodes[st.plans[i].fn_node].span;
                if st.plans[t].skip_reason[..] == EXTERN_EFFECTS_REASON {
                    mark_skip_effects_caller(st.plans[i], tname, sp);
                } else {
                    mark_skip_callee(st.plans[i], "calls skipped fn ", tname, sp);
                }
                changed = true;
                break;
            }
            if st.plans[t].may_abort && !st.plans[i].may_abort {
                st.plans[i].may_abort = true;
                changed = true;
            }
            if st.plans[t].uses_io && !st.plans[i].uses_io {
                st.plans[i].uses_io = true;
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

fn assign_may_abort(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    if (db.nodes[node_id].flags & ASSIGN_FLAG_INDEX) != 0 { return true; }
    let op = db.nodes[node_id].op_tok;
    if (op == TOK_DIVEQ || op == TOK_MODEQ) && !is_float_ty(db.nodes[node_id].ty_kind) { return true; }
    if st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
        return op == TOK_PLUSEQ || op == TOK_MINUSEQ || op == TOK_MULEQ || op == TOK_INC || op == TOK_DEC;
    }
    return false;
}

fn call_node_may_abort(db: const CompilerDb&, st: const AnalysisState&, plan_fn: i32, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let base = strip_ns_prefix(name);
    if k == AstKind.CallExpr {
        if name == "assert" || io_builtin_needs_io(name) { return true; }
        if base == "div_euclid" || base == "rem" || base == "abort" || base == "panic" {
            return true;
        }
    }
    if k == AstKind.UfcsCallExpr && is_buf_ufcs_name(name) {
        if name == "pop" || name == "pop_n" || name == "resize" || name == "move_from" { return true; }
        if (name == "push" || name == "append") && recv_is_bounded_buf(db, plan_fn, db.nodes[node_id].first) {
            return true;
        }
    }
    let idx = find_plan_by_node(db, st, node_id);
    return idx >= 0 && idx < st.plans.len && st.plans[idx].may_abort;
}

fn node_self_may_abort(db: const CompilerDb&, st: const AnalysisState&, plan_fn: i32, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    if k == AstKind.IndexExpr || k == AstKind.SliceExpr { return true; }
    if k == AstKind.AssignStmt { return assign_may_abort(db, st, node_id) || assign_fit_cap(db, node_id) >= 0; }
    if k == AstKind.LetDecl { return let_fit_cap(db, node_id) >= 0; }
    if k == AstKind.ReturnStmt { return return_needs_fit(db, node_id); }
    if k == AstKind.StructLit { return lit_needs_fit(db, node_id); }
    if k == AstKind.BinaryExpr {
        let op = db.nodes[node_id].op_tok;
        // Float `/` and `%` never abort (goose_spec.md §6.1).
        let int_div = (op == TOK_DIV || op == TOK_MOD) && !is_float_ty(db.nodes[node_id].ty_kind);
        return int_div || (st.debug_mode && is_debug_checked_bin(op, db.nodes[node_id].ty_kind));
    }
    if k == AstKind.UnaryExpr {
        return db.nodes[node_id].op_tok == TOK_MINUS && st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind);
    }
    if k == AstKind.CastExpr {
        return st.debug_mode && db.nodes[node_id].cast_mode == CastMode.CheckedAs && !is_float_ty(db.nodes[node_id].ty_kind);
    }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        return call_node_may_abort(db, st, plan_fn, node_id) || call_needs_fit(db, st, node_id);
    }
    return false;
}

recursive fn compute_node_abort(db: const CompilerDb&, st: AnalysisState&, plan_fn: i32, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if node_id < st.node_abort.len {
        let cached = st.node_abort[node_id];
        if cached != NODE_ABORT_UNKNOWN { return cached == NODE_ABORT_MAY; }
    }
    var aborts = node_self_may_abort(db, st, plan_fn, node_id);
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if compute_node_abort(db, st, plan_fn, child) { aborts = true; }
        child = db.nodes[child].next;
    }
    if node_id < st.node_abort.len {
        st.node_abort[node_id] = if aborts { NODE_ABORT_MAY } else { NODE_ABORT_PURE };
    }
    return aborts;
}

fn fill_node_abort_cache(db: const CompilerDb&, st: AnalysisState&) {
    st.node_abort.clear();
    for i in db.nodes.len { st.node_abort.push(NODE_ABORT_UNKNOWN); }
    for i in st.plans.len {
        if st.plans[i].selected && !st.plans[i].skipped && st.plans[i].body_node >= 0 {
            compute_node_abort(db, st, st.plans[i].fn_node, st.plans[i].body_node);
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

fn close_callee_closure(
    db:             const CompilerDb&,
    st:             AnalysisState&,
    has_filter:     bool,
    mono_templates: const i32[:],
    mono_nodes:     const i32[:],
) {
    let max_rounds = add_i32(st.plans.len as i32, 2);
    for round in max_rounds {
        st.callees.clear();
        for i in st.plans.len {
            if st.plans[i].selected { collect_fn_callees(db, st, i as i32); }
            else { st.plans[i].callee_start = 0; st.plans[i].callee_count = 0; }
        }
        if !has_filter && db.files.len <= 1 && mono_nodes.len == 0 { break; }
        var added = false;
        for i in st.plans.len {
            if !st.plans[i].selected || st.plans[i].skipped { continue; }
            let cs = st.plans[i].callee_start;
            let cc = st.plans[i].callee_count;
            for k in cc {
                let t = st.callees[add_i32(cs, k)];
                if t >= 0 && t < st.plans.len && !st.plans[t].selected && !i32_in_slice(mono_templates, st.plans[t].fn_node) {
                    st.plans[t].selected = true;
                    check_fn_header(db, st.plans[t], st.allow_io);
                    added = true;
                }
            }
        }
        if !added { break; }
    }
}

fn analyze_functions_mono(
    db:             const CompilerDb&,
    st:             AnalysisState&,
    filter_csv:     const u8[:],
    mono_templates: const i32[:],
    mono_nodes:     const i32[:],
) {
    collect_target_fns(db, st, mono_nodes);
    let has_filter = trim_ascii_ws(filter_csv).len > 0 && trim_ascii_ws(filter_csv) != "*";
    st.fn_filtered = has_filter;
    for i in st.plans.len {
        if i32_in_slice(mono_templates, st.plans[i].fn_node) {
            st.plans[i].selected = false;
            continue;
        }
        let is_targ = db.files[st.plans[i].file_id].is_target;
        let name = trim_ascii_ws(text_of(db, db.nodes[st.plans[i].fn_node].span));
        st.plans[i].selected = is_targ && (!has_filter || fn_matches_filter(name, filter_csv));
    }
    for i in st.plans.len {
        if st.plans[i].selected { check_fn_header(db, st.plans[i], st.allow_io); }
    }
    mark_type_overloads(db, st);
    close_callee_closure(db, st, has_filter, mono_templates, mono_nodes);
    mark_overloads(db, st);
    var cyc_stack: i32[>..<] = [];
    for i in st.plans.len { dfs_cycle(db, st, i as i32, cyc_stack); }
    finish_analysis(db, st);
}

// After the plans' own skips: skips reach callers and abort effects
// callees' callers, then the types and constants the rest use, and the
// order to write them in. Run again when the emitter skips more
// (settle_emit_skips).
fn finish_analysis(db: const CompilerDb&, st: AnalysisState&) {
    let max_rounds = add_i32(st.plans.len as i32, 2);
    for round in max_rounds {
        if !propagate_one_round(db, st) { break; }
    }
    st.used_types.clear();
    st.used_consts.clear();
    st.record_callees = false;
    for i in st.plans.len {
        if st.plans[i].selected && !st.plans[i].skipped {
            collect_header_types(db, st, st.plans[i].fn_node);
            if st.plans[i].body_node >= 0 { walk_body_node(db, st, i as i32, st.plans[i].body_node); }
        }
    }
    st.record_callees = true;
    if !close_and_sort_consts(db, st) {
        for i in st.plans.len {
            if st.plans[i].selected && !st.plans[i].skipped {
                mark_skip(st.plans[i], "cyclic const dependency", db.nodes[st.plans[i].fn_node].span);
            }
        }
    }
    fill_node_abort_cache(db, st);
    st.topo.clear();
    for i in st.plans.len {
        st.plans[i].visit_state = 0;
        st.plans[i].topo_order = -1;
    }
    for i in st.plans.len { dfs_topo(st, i as i32); }
}

fn analyze_functions(db: const CompilerDb&, st: AnalysisState&, filter_csv: const u8[:]) {
    var empty_t: i32[..1] = [];
    var empty_m: i32[..1] = [];
    analyze_functions_mono(db, st, filter_csv, empty_t[..], empty_m[..]);
}
