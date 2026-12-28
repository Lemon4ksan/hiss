// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Lean 4 formatting helpers: types, operators, literals, keywords, and namespaces.

import std;
import model.db;

fn lean_ty_kind_name(k: TyKind) -> const u8[:] {
    return match k {
        Void => "Unit",
        Bool => "Bool",
        I8 => "Int8",
        I16 => "Int16",
        I32 => "Int32",
        I64 => "Int64",
        U8 => "UInt8",
        U16 => "UInt16",
        U32 => "UInt32",
        U64 => "UInt64",
        F32 => "Float32",
        F64 => "Float",
        ByteSlice => "Array UInt8",
        ByteBuf => "Array UInt8",
        _ => "",
    };
}

fn strip_ty_quals(raw: const u8[:]) -> const u8[:], bool {
    var t = trim_ascii_ws(raw);
    var is_opt = false;
    if slice_ends_with(t, "?") && t.len > 1 {
        is_opt = true;
        t = trim_ascii_ws(t[..dec_i64(t.len)]);
    }
    let no_ref, _ = strip_ref_suffix_v2(t);
    t = trim_ascii_ws(no_ref);
    if slice_starts_with(t, "const ") {
        t = trim_ascii_ws(t[6..]);
    }
    if t.len >= 2 && t[0] == '(' && t[dec_i64(t.len)] == ')' {
        t = trim_ascii_ws(t[1..dec_i64(t.len)]);
        if slice_starts_with(t, "const ") {
            t = trim_ascii_ws(t[6..]);
        }
    }
    return t, is_opt;
}

fn lean_scalar_type(raw: const u8[:]) -> const u8[:] {
    let t, _ = strip_ty_quals(raw);
    if t == "u8[:]" || t == "u8[>..]" || t == "u8[>..<]" || is_bounded_byte_vec_ty(t) { return "Array UInt8"; }
    let pk = ty_kind_from_prim_name_v2(t);
    if pk != TyKind.Unknown { return lean_ty_kind_name(pk); }
    return strip_ns_prefix(t);
}

fn lean_type_needs_parens(raw: const u8[:]) -> bool {
    let t, is_opt = strip_ty_quals(raw);
    if is_opt { return true; }
    if t == "u8[:]" || t == "u8[>..]" || t == "u8[>..<]" || is_bounded_byte_vec_ty(t) { return true; }
    if slice_ends_with(t, "]") {
        let lb = find_outer_bracket(t);
        if lb > 0 && inc_i64(lb) < t.len {
            let dim = trim_ascii_ws(t[inc_i64(lb)..dec_i64(t.len)]);
            if classify_array_suffix(dim) != ArrayKind.None { return true; }
        }
    }
    return false;
}

recursive fn write_lean_array_type(elem: const u8[:], out: u8[>..]&) {
    out.append("Array ");
    if lean_type_needs_parens(elem) {
        out.append("(");
        write_lean_type(elem, out);
        out.append(")");
    } else {
        write_lean_type(elem, out);
    }
}

recursive fn write_lean_type(raw: const u8[:], out: u8[>..]&) {
    let t, is_opt = strip_ty_quals(raw);
    if is_opt {
        out.append("Option ");
        if lean_type_needs_parens(t) {
            out.append("(");
            write_lean_type(t, out);
            out.append(")");
        } else {
            write_lean_type(t, out);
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
            let ak = classify_array_suffix(dim);
            if ak != ArrayKind.None {
                write_lean_array_type(elem, out);
                return;
            }
        }
    }
    // A Goose scalar is Lean's own type; any other name is the program's.
    let pk = ty_kind_from_prim_name_v2(t);
    if pk != TyKind.Unknown {
        out.append(lean_ty_kind_name(pk));
        return;
    }
    write_lean_raw_ident(out, strip_ns_prefix(t));
}

fn lean_scalar_builtin_name(name: const u8[:]) -> const u8[:] {
    let base = strip_ns_prefix(name);
    if base == "min" { return "Hiss.min"; }
    if base == "max" { return "Hiss.max"; }
    if base == "clz" { return "Hiss.clz"; }
    if base == "ctz" { return "Hiss.ctz"; }
    if base == "popcount" { return "Hiss.popcount"; }
    if base == "mulhi_u64" { return "Hiss.mulhi_u64"; }
    if base == "read_u64le" { return "Hiss.read_u64le"; }
    if base == "div_euclid" { return "Hiss.div_euclid"; }
    if base == "rem" { return "Hiss.rem"; }
    if base == "abort" || base == "panic" { return "Hiss.abort"; }
    if base == "ct_barrier_u8" || base == "ct_barrier_u32" || base == "ct_barrier_u64" { return "id"; }
    return "";
}

// Every name Lean 4 reads as a keyword, which an identifier must quote as
// «name»: the identifier-like tokens of Lean v4.37.1's token table with
// `import Lean`, a superset of what a generated module (`import Hiss`) sees,
// with `rec` (`let rec`) and keywords of older toolchains. Quoting a name
// that is not a keyword changes nothing. lean/HissTests/LeanNamesProps.lean
// does not build on a toolchain with a keyword this table lacks.
let LEAN_KEYWORDS = [
    "Prop", "Sort", "StateRefT", "Type", "abbrev", "add_decl_doc", "admit",
    "assert_not_exists", "assert_not_imported", "at", "attribute", "axiom", "bif",
    "binder_predicate", "break", "builtin_cbv_simproc", "builtin_cbv_simproc_decl",
    "builtin_dsimproc", "builtin_dsimproc_decl", "builtin_grind_propagator",
    "builtin_initialize", "builtin_simproc", "builtin_simproc_decl", "by", "by_elab", "calc",
    "case", "catch", "cbv_eval", "cbv_simproc", "cbv_simproc_decl", "class", "coinductive",
    "coinductive_fixpoint", "continue", "conv", "dbg_trace", "declare_bitwise_int_theorems",
    "declare_bitwise_uint_theorems", "declare_command_config_elab",
    "declare_command_config_elab_legacy", "declare_config_elab", "declare_config_elab_legacy",
    "declare_core_config_elab", "declare_decidable_int_quantifiers",
    "declare_decidable_uint_quantifiers", "declare_eval_bin", "declare_eval_bin_bitwise",
    "declare_eval_bin_bool_pred", "declare_int_theorems", "declare_simp_like_tactic",
    "declare_sint_simprocs", "declare_syntax_cat", "declare_term_config_elab",
    "declare_uint_simprocs", "declare_uint_theorems", "decreasing_by", "def",
    "def_eval_config_item", "deprecated_module", "deprecated_syntax", "deriving", "do",
    "docs_to_verso", "dsimproc", "dsimproc_decl", "elab", "elab_rules", "elab_stx_quot",
    "else", "end", "eval_prec", "eval_prio", "example", "exists", "export", "exposing",
    "extends", "false", "finally", "for", "forall", "from", "fun", "generalizing",
    "grind_annotated", "grind_pattern", "grind_propagator", "have", "haveI", "hiding", "idbg",
    "if", "import", "in", "include", "include_str", "inductive", "inductive_fixpoint",
    "inferInstanceAs", "infix", "infixl", "infixr", "init_grind_norm", "init_quot",
    "initialize", "instance", "leading_parser", "lemma", "let", "letI", "let_delayed",
    "let_expr", "let_fun", "let_tmp", "local", "logNamedError", "logNamedErrorAt",
    "logNamedWarning", "logNamedWarningAt", "macro", "macro_rules", "match", "match_expr",
    "matches", "max_prec", "meta", "mod_cast", "module", "monotonicity_by", "mut", "mutual",
    "namespace", "nat_lit", "next", "no_index", "nofun", "nomatch", "noncomputable", "nonrec",
    "norm_cast_add_elim", "notation", "obtain", "omit", "opaque", "open", "partial",
    "partial_fixpoint", "postfix", "precedence", "prefix", "private", "protected", "public",
    "rec", "recall", "recommended_spelling", "register_builtin_option",
    "register_error_explanation", "register_grind_attr", "register_label_attr",
    "register_linter_set", "register_option", "register_parser_alias", "register_simp_attr",
    "register_sym_dsimp", "register_sym_simp", "register_sym_simp_attr", "register_tactic_tag",
    "renaming", "repeat", "reprove", "return", "run_cmd", "run_elab", "run_meta", "scoped",
    "seal", "section", "set_library_suggestions", "set_option", "show", "show_panel_widgets",
    "show_term", "show_term_elab", "simproc", "simproc_decl", "sorry", "structure", "suffices",
    "syntax", "tactic_alt", "tactic_extension", "tactic_name", "tactic_tag", "termination_by",
    "test_extern", "then", "theorem", "this", "throwError", "throwErrorAt", "throwNamedError",
    "throwNamedErrorAt", "trailing_parser", "true", "try", "unif_hint", "universe", "unless",
    "unlock_limits", "unsafe", "unseal", "until", "using", "variable", "where", "while",
    "with", "with_weak_namespace", "without_expected_type",
];

fn is_lean_keyword(s: const u8[:]) -> bool {
    guard s.len >= 2 else { return false; }
    for k in LEAN_KEYWORDS {
        if k == s { return true; }
    }
    return false;
}

fn write_lean_quoted(out: u8[>..]&, t: const u8[:]) {
    if is_lean_keyword(t) {
        out.append("«");
        out.append(t);
        out.append("»");
        return;
    }
    out.append(t);
}

// Names a Lean pattern reads as something other than a new variable, in a
// module that opens Hiss (Lean v4.37.1): a constructor or `[match_pattern]`
// constant (`none`, `some`, `rfl`, `isTrue`, `isFalse`), or a name of two
// declarations (`max` is Hiss.max and Max.max). Bound as `let (max, ok) :=`
// or in a match arm, the name is not bound. lean/HissTests/NamesProps.lean
// fails to build on a toolchain with a name this list lacks.
let LEAN_PATTERN_NAMES = ["cast", "get", "isFalse", "isTrue", "max", "min", "none", "rfl", "set", "some"];

// The names hiss's output uses: on their own or as the first part of a
// dotted name (`Id.run`, `Array UInt8`, `pure ()`, `Hiss.get`), and the names
// it declares and binds itself (`_ioFmtBytes`, `_m`, `_ioRes`, and `_h0`,
// `_h1`, ...: is_hiss_temp_name). A Goose name equal to one would hide it:
// a parameter `Id` from `Id.run`, a function `pure` from every `pure ()` of
// its module, a field `Int64` from the types of the fields after it.
let HISS_OUTPUT_NAMES = [
    "Abort", "Array", "BEq", "Bool", "ByteArray", "DecidableEq", "ExceptT", "Float", "Float32",
    "Hiss", "IO", "Id", "Inhabited", "Int16", "Int32", "Int64", "Int8", "MonadLift", "Option",
    "Repr", "Res", "String", "UInt16", "UInt32", "UInt64", "UInt8", "Unit", "_e", "_ioFmtBytes",
    "_ioRes", "_m", "_v", "decide", "default", "id", "none", "pure", "reprStr", "throw",
    "toString",
];

// `_h` and digits: the temporaries hiss binds (fresh_tmp, write_tmp_name).
fn is_hiss_temp_name(s: const u8[:]) -> bool {
    guard s.len > 2 && s[0] == '_' && s[1] == 'h' else { return false; }
    for b in s[2..] {
        if b < '0' || b > '9' { return false; }
    }
    return true;
}

fn is_hiss_output_name(s: const u8[:]) -> bool {
    if is_hiss_temp_name(s) { return true; }
    for k in HISS_OUTPUT_NAMES {
        if k == s { return true; }
    }
    return false;
}

// Whether a Goose name is written primed, `max'`: no Goose name has a
// prime, so the primed name is the program's alone.
fn is_lean_reserved_name(s: const u8[:]) -> bool {
    for k in LEAN_PATTERN_NAMES {
        if k == s { return true; }
    }
    return is_hiss_output_name(s);
}

// A Goose name as a Lean identifier: a keyword quoted, «def»; a name Lean
// or hiss's output already gives a meaning to primed, max'.
fn write_lean_raw_ident(out: u8[>..]&, t: const u8[:]) {
    if is_lean_reserved_name(t) {
        out.append(t);
        out.append("'");
        return;
    }
    write_lean_quoted(out, t);
}

fn write_lean_ident(out: u8[>..]&, name: const u8[:]) {
    write_lean_raw_ident(out, strip_ns_prefix(name));
}

// Text in a `--` line comment, each line break a space: the comment must
// not end before the text does.
fn write_comment_text(out: u8[>..]&, s: const u8[:]) {
    for b in s {
        out.push(if b == '\n' || b == '\r' { ' ' } else { b });
    }
}

// The names Lean declares in the namespace of a structure or inductive type
// as hiss declares them (Lean v4.37.1: `S.mk`, `S.rec`, `E.ofNat`, ...), and
// those of recursive types and older toolchains (`brecOn`, `toCtorIdx`). A
// field or variant of one of these names would be declared twice.
let LEAN_TYPE_MEMBERS = [
    "_sizeOf_1", "_sizeOf_inst", "below", "binductionOn", "brecOn", "casesOn", "ctorElim",
    "ctorElimType", "ctorIdx", "ibelow", "mk", "noConfusion", "noConfusionType", "ofNat",
    "ofNat_ctorIdx", "rec", "recOn", "toCtorIdx",
];

fn is_lean_type_member(s: const u8[:]) -> bool {
    for k in LEAN_TYPE_MEMBERS {
        if k == s { return true; }
    }
    return false;
}

// The names of hiss's output that a structure's field types and defaults
// use (`Int64`, `Array UInt8`, `(default : T)`, `none`, `Hiss.cast`): a field
// of the name would hide it from the fields after it, which Lean binds.
let HISS_FIELD_SCOPE_NAMES = [
    "Array", "Bool", "Float", "Float32", "Hiss", "Id", "Int16", "Int32", "Int64", "Int8",
    "Option", "UInt16", "UInt32", "UInt64", "UInt8", "Unit", "default", "none",
];

fn is_hiss_field_scope_name(s: const u8[:]) -> bool {
    for k in HISS_FIELD_SCOPE_NAMES {
        if k == s { return true; }
    }
    return false;
}

// A struct field or enum variant: a keyword quoted, and primed (`rec'`,
// which no Goose name can be) a name Lean gives a declaration of the type's
// own and a name the types and defaults of the fields after it use. A field
// is never bound in a pattern, and is not a local, so no other name needs
// it.
fn write_lean_member_ident(out: u8[>..]&, name: const u8[:]) {
    let t = strip_ns_prefix(name);
    if is_lean_type_member(t) || is_hiss_field_scope_name(t) {
        out.append(t);
        out.append("'");
        return;
    }
    write_lean_quoted(out, t);
}

fn sym_kind_group(k: SymKind) -> u8 {
    if k == SymKind.FnSym { return 1; }
    if k == SymKind.StructSym || k == SymKind.EnumSym || k == SymKind.TypeAliasSym { return 2; }
    if k == SymKind.ConstSym { return 3; }
    return 0;
}

fn ns_of_qual(qual: const u8[:]) -> const u8[:] {
    let t = trim_ascii_ws(qual);
    var last_sep: i64 = -1;
    for i in t.len {
        if add_i64(i, 1) < t.len && t[i] == ':' && t[inc_i64(i)] == ':' {
            last_sep = i;
        }
    }
    if last_sep < 0 { return ""; }
    return trim_ascii_ws(t[..last_sep]);
}

fn sym_list_has_ns_collision(db: const CompilerDb&, ids: const i32[:], sym_id: i32) -> bool {
    guard sym_id >= 0 && sym_id < db.symbols.len else { return false; }
    let grp = sym_kind_group(db.symbols[sym_id].kind);
    guard grp != 0 else { return false; }
    let my_name = strip_ns_prefix(text_of(db, db.symbols[sym_id].name_span));
    let my_ns = ns_of_qual(text_of(db, db.symbols[sym_id].qual_span));
    for i in ids.len {
        let si = ids[i];
        if si < 0 || si >= db.symbols.len || si == sym_id { continue; }
        if sym_kind_group(db.symbols[si].kind) != grp { continue; }
        let other_name = strip_ns_prefix(text_of(db, db.symbols[si].name_span));
        if other_name != my_name { continue; }
        let other_ns = ns_of_qual(text_of(db, db.symbols[si].qual_span));
        if other_ns != my_ns { return true; }
    }
    return false;
}

fn write_ns_mangled_prefix(out: u8[>..]&, ns: const u8[:]) {
    for b in ns {
        if b == ':' || b == '.' { out.push('_'); }
        else { out.push(b); }
    }
    out.append("__");
}

fn write_sym_unquoted_base(db: const CompilerDb&, sym_id: i32, ns_collide: bool, out: u8[>..]&) {
    guard sym_id >= 0 && sym_id < db.symbols.len else { return; }
    let raw_name = text_of(db, db.symbols[sym_id].name_span);
    let ns = ns_of_qual(text_of(db, db.symbols[sym_id].qual_span));
    if ns.len > 0 && ns_collide {
        write_ns_mangled_prefix(out, ns);
    }
    out.append(strip_ns_prefix(raw_name));
}

fn write_lean_sym_ident(db: const CompilerDb&, sym_id: i32, ns_collide: bool, out: u8[>..]&) {
    guard sym_id >= 0 && sym_id < db.symbols.len else { return; }
    let raw_name = text_of(db, db.symbols[sym_id].name_span);
    let ns = ns_of_qual(text_of(db, db.symbols[sym_id].qual_span));
    if ns.len > 0 && ns_collide {
        write_ns_mangled_prefix(out, ns);
        out.append(strip_ns_prefix(raw_name));
        return;
    }
    write_lean_ident(out, raw_name);
}

fn write_mangled_array_tag(dim: const u8[:], out: u8[>..]&) {
    let ak = classify_array_suffix(dim);
    if ak == ArrayKind.Slice { out.append("_sl"); return; }
    if ak == ArrayKind.Grow { out.append("_gv"); return; }
    if ak == ArrayKind.GrowShrink { out.append("_gs"); return; }
    if ak == ArrayKind.Bounded {
        out.append("_bv");
        let n = trim_ascii_ws(if slice_starts_with(dim, "..") { dim[2..] } else { dim });
        for b in n {
            if (b >= '0' && b <= '9') || (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') { out.push(b); }
        }
        return;
    }
    if ak == ArrayKind.Fixed {
        out.append("_a");
        for b in dim {
            if (b >= '0' && b <= '9') || (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') { out.push(b); }
        }
        return;
    }
    out.push('_');
}

recursive fn write_mangled_param_ty(raw_ty: const u8[:], out: u8[>..]&) {
    let t, is_opt = strip_ty_quals(raw_ty);
    if is_opt { out.append("opt_"); }
    if slice_ends_with(t, "]") {
        let lb = find_outer_bracket(t);
        if lb > 0 && inc_i64(lb) < t.len {
            let elem = trim_ascii_ws(t[..lb]);
            let dim = trim_ascii_ws(t[inc_i64(lb)..dec_i64(t.len)]);
            write_mangled_param_ty(elem, out);
            write_mangled_array_tag(dim, out);
            return;
        }
    }
    for b in t {
        let ok = (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_';
        if ok { out.push(b); }
        else if b == '[' || b == ']' || b == ':' || b == '.' || b == '>' || b == '<' || b == ' ' {
            if out.len == 0 || out[dec_i64(out.len)] != '_' { out.push('_'); }
        }
    }
}

fn write_arity_suffix(arity: i32, out: u8[>..]&) {
    out.push('_');
    format_int(out, arity);
}

fn write_mangled_fn_ident(
    db:           const CompilerDb&,
    fn_node:      i32,
    fn_sym:       i32,
    mangle_arity: bool,
    mangle_types: bool,
    ns_collide:   bool,
    out:          u8[>..]&,
) {
    let ns = if fn_sym >= 0 && fn_sym < db.symbols.len {
        ns_of_qual(text_of(db, db.symbols[fn_sym].qual_span))
    } else {
        ""
    };
    if !mangle_arity && !mangle_types {
        if ns.len > 0 && ns_collide {
            write_ns_mangled_prefix(out, ns);
            out.append(strip_ns_prefix(text_of(db, db.symbols[fn_sym].name_span)));
            return;
        }
        if fn_sym >= 0 {
            write_lean_ident(out, text_of(db, db.symbols[fn_sym].name_span));
        } else {
            write_lean_ident(out, text_of(db, db.nodes[fn_node].span));
        }
        return;
    }
    if ns.len > 0 && ns_collide {
        write_ns_mangled_prefix(out, ns);
    }
    out.append(strip_ns_prefix(text_of(db, db.nodes[fn_node].span)));
    if mangle_arity {
        write_arity_suffix(count_fn_params(db, fn_node), out);
    }
    if mangle_types {
        var child = db.nodes[fn_node].first;
        for step in db.nodes.len {
            guard child >= 0 && child < db.nodes.len else { break; }
            if db.nodes[child].kind == AstKind.ParamDecl {
                out.append("__");
                write_mangled_param_ty(text_of(db, db.nodes[child].aux_span), out);
            }
            child = db.nodes[child].next;
        }
    }
}

fn write_lean_int_lit(out: u8[>..]&, raw: const u8[:]) {
    let t = trim_ascii_ws(raw);
    for b in t {
        if b != '_' {
            out.push(b);
        }
    }
}

fn write_lean_float_lit(out: u8[>..]&, raw: const u8[:]) {
    let t = trim_ascii_ws(raw);
    for b in t {
        if b != '_' {
            out.push(b);
        }
    }
}

fn hex_nibble_checked(b: u8) -> i32, bool {
    if b >= '0' && b <= '9' { return b - '0', true; }
    if b >= 'a' && b <= 'f' { return 10 + (b - 'a'), true; }
    if b >= 'A' && b <= 'F' { return 10 + (b - 'A'), true; }
    return 0, false;
}

fn decode_utf8_char(s: const u8[:]) -> i64 {
    guard s.len > 0 else { return 0; }
    let b0 = s[0] as i64;
    if b0 < 0x80 || s.len < 2 { return b0; }
    if (b0 & 0xE0) == 0xC0 && s.len >= 2 {
        return ((b0 & 0x1F) << 6) | ((s[1] as i64) & 0x3F);
    }
    if (b0 & 0xF0) == 0xE0 && s.len >= 3 {
        return ((b0 & 0x0F) << 12) | (((s[1] as i64) & 0x3F) << 6) | ((s[2] as i64) & 0x3F);
    }
    if (b0 & 0xF8) == 0xF0 && s.len >= 4 {
        return ((b0 & 0x07) << 18) | (((s[1] as i64) & 0x3F) << 12)
            | (((s[2] as i64) & 0x3F) << 6) | ((s[3] as i64) & 0x3F);
    }
    return b0;
}

fn decode_char_literal(raw: const u8[:]) -> i64 {
    let t = trim_ascii_ws(raw);
    guard t.len >= 3 && t[0] == '\'' && t[dec_i64(t.len)] == '\'' else { return 0; }
    let inner = t[1..dec_i64(t.len)];
    guard inner.len > 0 else { return 0; }
    if inner[0] != '\\' {
        return decode_utf8_char(inner);
    }
    guard inner.len >= 2 else { return 0; }
    let esc = inner[1];
    if esc == 'n' { return 10; }
    if esc == 'r' { return 13; }
    if esc == 't' { return 9; }
    if esc == '0' { return 0; }
    if esc == '\\' { return 92; }
    if esc == '\'' { return 39; }
    if esc == '"' { return 34; }
    if esc == 'x' && inner.len >= 4 {
        let hi, hok = hex_nibble_checked(inner[2]);
        let lo, lok = hex_nibble_checked(inner[3]);
        if hok && lok { return hi * 16 + lo; }
        return 0;
    }
    return esc;
}

fn decode_str_escape(inner: const u8[:], pos: i64) -> u8, i64, bool {
    let next = inc_i64(pos);
    guard next < inner.len else { return '\\', pos, false; }
    let esc = inner[next];
    if esc == 'n' { return 10, next, true; }
    if esc == 'r' { return 13, next, true; }
    if esc == 't' { return 9, next, true; }
    if esc == '0' { return 0, next, true; }
    if esc == '\\' { return 92, next, true; }
    if esc == '"' { return 34, next, true; }
    if esc == '\'' { return 39, next, true; }
    if esc == 'x' {
        guard add_i64(pos, 3) < inner.len else { return 0, next, false; }
        let hi, hok = hex_nibble_checked(inner[add_i64(pos, 2)]);
        let lo, lok = hex_nibble_checked(inner[add_i64(pos, 3)]);
        if !hok || !lok { return 0, add_i64(pos, 3), false; }
        return (hi * 16 + lo) as! u8, add_i64(pos, 3), true;
    }
    return esc, next, false;
}

fn write_raw_bytes_slice(out: u8[>..]&, s: const u8[:]) {
    if s.len == 0 {
        out.append("(#[] : Array UInt8)");
        return;
    }
    out.append("(#[");
    for i in s.len {
        if i > 0 { out.append(", "); }
        format_int(out, s[i]);
    }
    out.append("] : Array UInt8)");
}

fn write_lean_raw_string_lit(out: u8[>..]&, t: const u8[:]) {
    let inner = t[3..sub_i64(t.len, 3)];
    var norm: u8[>..] = [];
    var i:    i64     = 0;
    for step in inner.len {
        guard i < inner.len else { break; }
        if inner[i] == '\r' && inc_i64(i) < inner.len && inner[inc_i64(i)] == '\n' {
            norm.push('\n');
            i = add_i64(i, 2);
            continue;
        }
        norm.push(inner[i]);
        i = inc_i64(i);
    }
    let body, multi = raw_string_text_lines(norm[..]);
    if !multi {
        write_raw_bytes_slice(out, norm[..]);
        return;
    }
    var last_nl: i64 = -1;
    for j in body.len {
        if body[j] == '\n' { last_nl = j; }
    }
    let margin = if last_nl >= 0 { body[inc_i64(last_nl)..] } else { body };
    let content = if last_nl >= 0 { body[..last_nl] } else { "" };
    var dedented:   u8[>..] = [];
    var line_start: i64     = 0;
    for step in inc_i64(content.len) {
        guard last_nl >= 0 else { break; }
        let rem = content[line_start..];
        let nl = slice_find(rem, "\n");
        let line_end = if nl >= 0 { add_i64(line_start, nl) } else { content.len };
        let line = content[line_start..line_end];
        if line_start > 0 { dedented.push('\n'); }
        // A line that does not start with the margin is blank (the lexer
        // checks it), and holds nothing.
        if slice_starts_with(line, margin) { dedented.append(line[margin.len..]); }
        if nl < 0 { break; }
        line_start = inc_i64(line_end);
    }
    write_raw_bytes_slice(out, dedented[..]);
}

// A """ string's lines, past its opening line, where that holds nothing but
// spaces and tabs: the string spans lines, its text starting on the next
// one (goose_spec.md §2).
fn raw_string_text_lines(norm: const u8[:]) -> const u8[:], bool {
    for i in norm.len {
        let b = norm[i];
        if b == '\n' { return norm[inc_i64(i)..], true; }
        guard b == ' ' || b == '\t' else { return norm, false; }
    }
    return norm, false;
}

fn write_lean_byte_array_lit(out: u8[>..]&, raw: const u8[:]) {
    let t = trim_ascii_ws(raw);
    if t.len >= 6 && slice_starts_with(t, "\"\"\"") && slice_ends_with(t, "\"\"\"") {
        write_lean_raw_string_lit(out, t);
        return;
    }
    guard t.len >= 2 && t[0] == '"' && t[dec_i64(t.len)] == '"' else {
        out.append("(#[] : Array UInt8)");
        return;
    }
    let inner = t[1..dec_i64(t.len)];
    if inner.len == 0 {
        out.append("(#[] : Array UInt8)");
        return;
    }
    out.append("(#[");
    var i: i64 = 0;
    var first = true;
    for step in inner.len {
        guard i < inner.len else { break; }
        var b = inner[i];
        if b == '\\' {
            let db, ni, _ = decode_str_escape(inner, i);
            b = db;
            i = ni;
        }
        if !first { out.append(", "); }
        format_int(out, b);
        first = false;
        i = inc_i64(i);
    }
    out.append("] : Array UInt8)");
}

fn strip_goose_comments(s: const u8[:], out: u8[>..]&) {
    var quote:   u8   = 0;
    var esc:     bool = false;
    var bdepth:  i32  = 0;
    var in_line: bool = false;
    var i:       i64  = 0;
    for step in s.len {
        guard i < s.len else { break; }
        let b = s[i];
        if in_line {
            if b == '\n' { in_line = false; out.push('\n'); }
            i = inc_i64(i);
            continue;
        }
        if bdepth > 0 {
            if b == '/' && inc_i64(i) < s.len && s[inc_i64(i)] == '*' {
                bdepth = inc_i32(bdepth);
                i = add_i64(i, 2);
                continue;
            }
            if b == '*' && inc_i64(i) < s.len && s[inc_i64(i)] == '/' {
                bdepth = dec_i32(bdepth);
                i = add_i64(i, 2);
                continue;
            }
            i = inc_i64(i);
            continue;
        }
        if esc { esc = false; out.push(b); i = inc_i64(i); continue; }
        if quote != 0 {
            if b == '\\' { esc = true; }
            else if b == quote { quote = 0; }
            out.push(b);
            i = inc_i64(i);
            continue;
        }
        if b == '/' && inc_i64(i) < s.len && s[inc_i64(i)] == '/' {
            in_line = true;
            i = add_i64(i, 2);
            continue;
        }
        if b == '/' && inc_i64(i) < s.len && s[inc_i64(i)] == '*' {
            bdepth = 1;
            i = add_i64(i, 2);
            continue;
        }
        if b == '\'' || b == '"' { quote = b; }
        out.push(b);
        i = inc_i64(i);
    }
}

fn split_top_delim(s: const u8[:], delim: u8) -> const u8[:], const u8[:], bool {
    var quote: u8   = 0;
    var esc:   bool = false;
    var depth: i32  = 0;
    for i in s.len {
        let b = s[i];
        if esc { esc = false; continue; }
        if quote != 0 {
            if b == '\\' { esc = true; }
            else if b == quote { quote = 0; }
            continue;
        }
        if b == '\'' || b == '"' { quote = b; continue; }
        if b == '(' || b == '[' || b == '{' { depth = inc_i32(depth); continue; }
        if (b == ')' || b == ']' || b == '}') && depth > 0 { depth = dec_i32(depth); continue; }
        if b == delim && depth == 0 {
            let head = s[..i];
            let tail = if inc_i64(i) <= s.len { s[inc_i64(i)..] } else { "" };
            return head, tail, true;
        }
    }
    return s, "", false;
}

fn split_array_elem(s: const u8[:]) -> const u8[:], const u8[:], bool {
    return split_top_delim(s, ',');
}

fn write_lean_const_struct_lit(raw: const u8[:], out: u8[>..]&) -> bool {
    let lb = slice_find(raw, "{");
    guard lb >= 0 && slice_ends_with(raw, "}") else { return false; }
    let tname = trim_ascii_ws(raw[..lb]);
    let inner = trim_ascii_ws(raw[inc_i64(lb)..dec_i64(raw.len)]);
    if tname.len > 0 { out.append("({ "); } else { out.append("{ "); }
    var rest = inner;
    var first = true;
    for step in inc_i64(inner.len) {
        let part, tail, has_comma = split_top_delim(rest, ',');
        let p = trim_ascii_ws(part);
        if p.len > 0 && p != ".." {
            let col = slice_find(p, ":");
            guard col > 0 && inc_i64(col) < p.len else { return false; }
            let fname = trim_ascii_ws(p[..col]);
            let fval = trim_ascii_ws(p[inc_i64(col)..]);
            if !first { out.append(", "); }
            write_lean_member_ident(out, fname);
            out.append(" := ");
            if !write_lean_array_elem_checked(fval, out) { return false; }
            first = false;
        }
        if !has_comma { break; }
        rest = tail;
    }
    if tname.len > 0 {
        out.append(" } : ");
        write_lean_ident(out, tname);
        out.append(")");
    } else {
        out.append(" }");
    }
    return true;
}

fn is_plain_ident_str(s: const u8[:]) -> bool {
    guard s.len > 0 else { return false; }
    for i in s.len {
        let b = s[i];
        let al = (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || b == '_';
        let num = b >= '0' && b <= '9';
        if i == 0 && !al { return false; }
        if !al && !num && b != ':' && b != '.' { return false; }
    }
    return true;
}

recursive fn write_lean_array_elem_checked(raw: const u8[:], out: u8[>..]&) -> bool {
    let p = trim_ascii_ws(raw);
    guard p.len > 0 else { return true; }
    if p == "true" || p == "false" {
        out.append(p);
        return true;
    }
    if p[0] == '\'' {
        format_int(out, decode_char_literal(p));
        return true;
    }
    if p[0] == '"' {
        write_lean_byte_array_lit(out, p);
        return true;
    }
    if p[0] == '[' && slice_ends_with(p, "]") {
        write_lean_array_lit_clean(trim_ascii_ws(p[1..dec_i64(p.len)]), out);
        return true;
    }
    if slice_find(p, "{") >= 0 && slice_ends_with(p, "}") {
        return write_lean_const_struct_lit(p, out);
    }
    if (p[0] >= '0' && p[0] <= '9') || p[0] == '-' {
        if slice_find(p, " ") >= 0 || slice_find(p, "&") >= 0 || slice_find(p, "|") >= 0
            || slice_find(p, "<") >= 0 || slice_find(p, ">") >= 0 {
            return false;
        }
        write_lean_int_lit(out, p);
        return true;
    }
    guard is_plain_ident_str(p) else { return false; }
    let clean = strip_ns_prefix(p);
    let dot = slice_find(clean, ".");
    if dot > 0 && inc_i64(dot) < clean.len {
        write_lean_ident(out, trim_ascii_ws(clean[..dot]));
        out.append(".");
        write_lean_member_ident(out, trim_ascii_ws(clean[inc_i64(dot)..]));
        return true;
    }
    write_lean_ident(out, clean);
    return true;
}

recursive fn write_lean_array_elem(raw: const u8[:], out: u8[>..]&) {
    let _ = write_lean_array_elem_checked(raw, out);
}

fn count_array_elems(raw: const u8[:]) -> i32 {
    var clean: u8[>..] = [];
    strip_goose_comments(raw, clean);
    var rest = trim_ascii_ws(clean[..]);
    guard rest.len > 0 else { return 0; }
    var count: i32 = 0;
    for step in inc_i64(rest.len) {
        let part, tail, has_comma = split_array_elem(rest);
        if trim_ascii_ws(part).len > 0 {
            count = inc_i32(count);
        }
        if !has_comma { break; }
        rest = tail;
    }
    return count;
}

fn write_chunked_array_const(
    name:       const u8[:],
    chunk_base: const u8[:],
    raw_ty:     const u8[:],
    raw:        const u8[:],
    out:        u8[>..]&,
) -> bool {
    var clean: u8[>..] = [];
    strip_goose_comments(raw, clean);
    let t = trim_ascii_ws(clean[..]);
    var rest = t;
    var chunk_idx: i32 = 0;
    var in_chunk:  i32 = 0;
    var opened = false;
    var ok = true;
    for step in inc_i64(t.len) {
        let part, tail, has_comma = split_array_elem(rest);
        let p = trim_ascii_ws(part);
        if p.len > 0 {
            if !opened {
                out.append("private def ");
                out.append(chunk_base);
                out.append("_c");
                format_int(out, chunk_idx);
                out.append(" : ");
                write_lean_type(raw_ty, out);
                out.append(" := #[");
                opened = true;
                in_chunk = 0;
            } else if in_chunk >= 256 {
                out.append("]\n\n");
                chunk_idx = inc_i32(chunk_idx);
                out.append("private def ");
                out.append(chunk_base);
                out.append("_c");
                format_int(out, chunk_idx);
                out.append(" : ");
                write_lean_type(raw_ty, out);
                out.append(" := #[");
                in_chunk = 0;
            } else {
                out.append(", ");
                if (in_chunk % 16) == 0 { out.append("\n  "); }
            }
            if !write_lean_array_elem_checked(p, out) { ok = false; }
            in_chunk = inc_i32(in_chunk);
        }
        if !has_comma { break; }
        rest = tail;
    }
    if opened { out.append("]\n\n"); }
    out.append("def ");
    out.append(name);
    out.append(" : ");
    write_lean_type(raw_ty, out);
    out.append(" := (#[");
    let num_chunks = inc_i32(chunk_idx);
    for ci in num_chunks {
        if ci > 0 { out.append(", "); }
        out.append(chunk_base);
        out.append("_c");
        format_int(out, ci);
    }
    out.append("] : Array (");
    write_lean_type(raw_ty, out);
    out.append(")).flatten\n\n");
    return ok;
}

recursive fn write_lean_array_lit_clean(t: const u8[:], out: u8[>..]&) {
    if t.len == 0 {
        out.append("#[]");
        return;
    }
    let val_part, cnt_part, has_semi = split_top_delim(t, ';');
    if has_semi {
        out.append("(Array.replicate ");
        let c = trim_ascii_ws(cnt_part);
        write_lean_int_lit(out, c);
        out.append(" (");
        write_lean_array_elem(val_part, out);
        out.append("))");
        return;
    }
    var rest = t;
    var in_chunk: i32 = 0;
    out.append("#[");
    for step in inc_i64(t.len) {
        let part, tail, has_comma = split_array_elem(rest);
        let p = trim_ascii_ws(part);
        if p.len > 0 {
            if in_chunk > 0 {
                out.append(", ");
            }
            if in_chunk > 0 && (in_chunk % 16) == 0 {
                out.append("\n  ");
            }
            write_lean_array_elem(p, out);
            in_chunk = inc_i32(in_chunk);
        }
        if !has_comma { break; }
        rest = tail;
    }
    out.append("]");
}

fn write_lean_array_lit(raw: const u8[:], out: u8[>..]&) {
    if slice_find(raw, "//") < 0 && slice_find(raw, "/*") < 0 {
        write_lean_array_lit_clean(trim_ascii_ws(raw), out);
        return;
    }
    var clean: u8[>..] = [];
    strip_goose_comments(raw, clean);
    write_lean_array_lit_clean(trim_ascii_ws(clean[..]), out);
}

fn is_all_ascii_digits(s: const u8[:]) -> bool {
    guard s.len > 0 else { return false; }
    for b in s {
        guard b >= '0' && b <= '9' else { return false; }
    }
    return true;
}

recursive fn write_lean_default_ty(raw_ty: const u8[:], out: u8[>..]&) {
    let ty_s, is_opt = strip_ty_quals(raw_ty);
    if is_opt {
        out.append("(none : ");
        write_lean_type(raw_ty, out);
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
        write_lean_default_ty(elem_s, out);
        out.append(")");
        return;
    }
    if ty_s == "u8[:]" || ty_s == "u8[>..]" || ty_s == "u8[>..<]" || is_bounded_byte_vec_ty(ty_s) {
        out.append("(#[] : Array UInt8)");
        return;
    }
    out.append("(default : ");
    write_lean_type(ty_s, out);
    out.append(")");
}

fn write_lean_default_expr(raw: const u8[:], out: u8[>..]&) {
    let t = trim_ascii_ws(raw);
    guard slice_starts_with(t, "default<") && slice_ends_with(t, ">()") && t.len > 11 else {
        out.append("default");
        return;
    }
    let ty_s = trim_ascii_ws(t[8..sub_i64(t.len, 3)]);
    write_lean_default_ty(ty_s, out);
}

fn write_lean_bin_op_checked(out: u8[>..]&, op: u8) -> bool {
    if op == TOK_PLUS { out.append(" + "); return true; }
    if op == TOK_MINUS { out.append(" - "); return true; }
    if op == TOK_MUL { out.append(" * "); return true; }
    if op == TOK_EQ { out.append(" == "); return true; }
    if op == TOK_NE { out.append(" != "); return true; }
    if op == TOK_LT { out.append(" < "); return true; }
    if op == TOK_LE { out.append(" <= "); return true; }
    if op == TOK_GT { out.append(" > "); return true; }
    if op == TOK_GE { out.append(" >= "); return true; }
    if op == TOK_ANDAND { out.append(" && "); return true; }
    if op == TOK_OROR { out.append(" || "); return true; }
    if op == TOK_AMP { out.append(" &&& "); return true; }
    if op == TOK_PIPE { out.append(" ||| "); return true; }
    if op == TOK_CARET { out.append(" ^^^ "); return true; }
    return false;
}

fn write_lean_bin_op(out: u8[>..]&, op: u8) {
    let _ = write_lean_bin_op_checked(out, op);
}

fn write_count_nat_suffix(tk: TyKind, out: u8[>..]&) {
    if tk == TyKind.U8 || tk == TyKind.U16 || tk == TyKind.U32 || tk == TyKind.U64 {
        out.append(".toNat");
        return;
    }
    out.append(".toNatClampNeg");
}

fn debug_bin_helper(op: u8) -> const u8[:] {
    if op == TOK_PLUS { return "Hiss.addChecked"; }
    if op == TOK_MINUS { return "Hiss.subChecked"; }
    if op == TOK_MUL { return "Hiss.mulChecked"; }
    if op == TOK_DIV { return "Hiss.divChecked"; }
    return "";
}

fn compound_to_bin_op(op: u8) -> u8 {
    if op == TOK_PLUSEQ || op == TOK_INC { return TOK_PLUS; }
    if op == TOK_MINUSEQ || op == TOK_DEC { return TOK_MINUS; }
    if op == TOK_MULEQ { return TOK_MUL; }
    if op == TOK_DIVEQ { return TOK_DIV; }
    if op == TOK_MODEQ { return TOK_MOD; }
    if op == TOK_ANDEQ { return TOK_AMP; }
    if op == TOK_OREQ { return TOK_PIPE; }
    if op == TOK_XOREQ { return TOK_CARET; }
    if op == TOK_SHLEQ { return TOK_SHL; }
    if op == TOK_SHREQ { return TOK_SHR; }
    return 0;
}

fn write_indent(out: u8[>..]&, depth: i32) {
    for i in depth {
        out.append("  ");
    }
}

fn stem_of_path(path: const u8[:]) -> const u8[:] {
    var start: i64 = 0;
    for i in path.len {
        if path[i] == '/' || path[i] == '\\' {
            start = inc_i64(i);
        }
    }
    let file = if start <= path.len { path[start..] } else { path };
    var dot: i64 = -1;
    for i in file.len {
        if file[i] == '.' {
            dot = i;
        }
    }
    return if dot > 0 && dot <= file.len { file[..dot] } else { file };
}

fn write_pascal_case(out: u8[>..]&, s: const u8[:]) {
    var cap_next = true;
    for b in s {
        if b == '_' || b == '-' || b == ' ' || b == '.' {
            cap_next = true;
            continue;
        }
        let is_lower = b >= 'a' && b <= 'z';
        if cap_next && is_lower {
            out.push(b - 32);
        } else {
            out.push(b);
        }
        cap_next = false;
    }
}

fn write_escaped_ns(ns: const u8[:], out: u8[>..]&) {
    var rest = trim_ascii_ws(ns);
    var first = true;
    for step in inc_i64(rest.len) {
        let part, tail, has_dot = split_at_str(rest, ".");
        if !first { out.push('.'); }
        write_lean_raw_ident(out, trim_ascii_ws(part));
        first = false;
        if !has_dot { break; }
        rest = tail;
    }
}

fn write_lean_namespace(db: const CompilerDb&, path: const u8[:], ns_override: const u8[:], out: u8[>..]&) {
    let ov = trim_ascii_ws(ns_override);
    if ov.len > 0 {
        write_escaped_ns(ov, out);
        return;
    }
    if db.files.len > 0 {
        let decl_ns = trim_ascii_ws(text_of(db, db.files[0].ns_span));
        if decl_ns.len > 0 {
            write_escaped_ns(decl_ns, out);
            return;
        }
    }
    let stem = stem_of_path(path);
    if stem.len == 0 {
        out.append("GooseModule");
        return;
    }
    write_pascal_case(out, stem);
}
