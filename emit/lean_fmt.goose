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
        ByteSlice => "Array UInt8",
        ByteBuf => "Array UInt8",
        _ => "",
    };
}

fn lean_scalar_type(raw: const u8[:]) -> const u8[:] {
    var t = trim_ascii_ws(raw);
    if slice_starts_with(t, "const ") {
        t = trim_ascii_ws(t[6..]);
    }
    if slice_ends_with(t, "&") {
        t = trim_ascii_ws(t[..dec_i64(t.len)]);
    }
    if t == "u8[:]" || t == "u8[>..]" || is_bounded_byte_vec_ty(t) { return "Array UInt8"; }
    let pk = ty_kind_from_prim_name(t);
    if pk != TyKind.Unknown { return lean_ty_kind_name(pk); }
    return strip_ns_prefix(t);
}

fn write_lean_type(raw: const u8[:], out: u8[>..]&) {
    var t = trim_ascii_ws(raw);
    if slice_starts_with(t, "const ") {
        t = trim_ascii_ws(t[6..]);
    }
    if slice_ends_with(t, "&") {
        t = trim_ascii_ws(t[..dec_i64(t.len)]);
    }
    if t == "u8[:]" || t == "u8[>..]" {
        out.append("Array UInt8");
        return;
    }
    if slice_ends_with(t, "[>..]") && t.len > 5 {
        let elem = trim_ascii_ws(t[..sub_i64(t.len, 5)]);
        out.append("Array ");
        let inner = lean_scalar_type(elem);
        if slice_find(inner, " ") >= 0 { out.append("("); out.append(inner); out.append(")"); }
        else { out.append(inner); }
        return;
    }
    if slice_ends_with(t, "[:]") && t.len > 3 {
        let elem = trim_ascii_ws(t[..sub_i64(t.len, 3)]);
        out.append("Array ");
        out.append(lean_scalar_type(elem));
        return;
    }
    let farr_elem, is_farr = split_fixed_array_ty(t);
    if is_farr {
        out.append("Array ");
        if farr_elem == "const u8[:]" || farr_elem == "u8[:]" {
            out.append("(Array UInt8)");
        } else {
            out.append(lean_scalar_type(farr_elem));
        }
        return;
    }
    out.append(lean_scalar_type(t));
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
    return "";
}

fn is_lean_kw_part1(s: const u8[:]) -> bool {
    if s == "def" || s == "fun" || s == "end" || s == "at" || s == "from" { return true; }
    if s == "have" || s == "show" || s == "by" || s == "do" || s == "then" { return true; }
    if s == "else" || s == "if" || s == "match" || s == "with" || s == "let" { return true; }
    if s == "in" || s == "open" || s == "namespace" || s == "section" || s == "theorem" { return true; }
    if s == "where" || s == "structure" || s == "inductive" || s == "instance" { return true; }
    return s == "class" || s == "deriving" || s == "mut" || s == "return" || s == "for";
}

fn is_lean_kw_part2(s: const u8[:]) -> bool {
    if s == "unless" || s == "try" || s == "catch" || s == "finally" || s == "break" { return true; }
    if s == "continue" || s == "repeat" || s == "macro" || s == "syntax" || s == "local" { return true; }
    if s == "private" || s == "protected" || s == "variable" || s == "universe" { return true; }
    if s == "example" || s == "abbrev" || s == "axiom" || s == "import" || s == "export" { return true; }
    if s == "rec" || s == "nomatch" || s == "opaque" || s == "partial" || s == "unsafe" || s == "mutual" { return true; }
    if s == "prefix" || s == "meta" || s == "matches" { return true; }
    return s == "Type" || s == "Prop" || s == "Sort" || s == "true" || s == "false";
}

fn is_lean_keyword(s: const u8[:]) -> bool {
    guard s.len >= 2 && s.len <= 9 else { return false; }
    return is_lean_kw_part1(s) || is_lean_kw_part2(s);
}

fn write_lean_ident(out: u8[>..]&, name: const u8[:]) {
    let t = strip_ns_prefix(name);
    if is_lean_keyword(t) {
        out.append("«");
        out.append(t);
        out.append("»");
        return;
    }
    out.append(t);
}

fn write_lean_int_lit(out: u8[>..]&, raw: const u8[:]) {
    let t = trim_ascii_ws(raw);
    for b in t {
        if b != '_' {
            out.push(b);
        }
    }
}

fn hex_nibble(b: u8) -> i32 {
    if b >= '0' && b <= '9' { return b - '0'; }
    if b >= 'a' && b <= 'f' { return 10 + (b - 'a'); }
    if b >= 'A' && b <= 'F' { return 10 + (b - 'A'); }
    return 0;
}

fn decode_char_literal(raw: const u8[:]) -> i64 {
    let t = trim_ascii_ws(raw);
    guard t.len >= 3 && t[0] == '\'' else { return 0; }
    if t[1] != '\\' {
        return t[1];
    }
    guard t.len >= 4 else { return 0; }
    let esc = t[2];
    if esc == 'n' { return 10; }
    if esc == 'r' { return 13; }
    if esc == 't' { return 9; }
    if esc == '0' { return 0; }
    if esc == '\\' { return 92; }
    if esc == '\'' { return 39; }
    if esc == '"' { return 34; }
    if esc == 'x' && t.len >= 6 {
        return hex_nibble(t[3]) * 16 + hex_nibble(t[4]);
    }
    return esc;
}

fn decode_str_escape(inner: const u8[:], pos: i64) -> u8, i64 {
    let next = inc_i64(pos);
    guard next < inner.len else { return '\\', pos; }
    let esc = inner[next];
    if esc == 'n' { return 10, next; }
    if esc == 'r' { return 13, next; }
    if esc == 't' { return 9, next; }
    if esc == '0' { return 0, next; }
    if esc == '\\' { return 92, next; }
    if esc == '"' { return 34, next; }
    if esc == '\'' { return 39, next; }
    if esc == 'x' && add_i64(pos, 3) < inner.len {
        let hi = hex_nibble(inner[add_i64(pos, 2)]);
        let lo = hex_nibble(inner[add_i64(pos, 3)]);
        return (hi * 16 + lo) as! u8, add_i64(pos, 3);
    }
    return esc, next;
}

fn write_lean_byte_array_lit(out: u8[>..]&, raw: const u8[:]) {
    let t = trim_ascii_ws(raw);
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
            let db, ni = decode_str_escape(inner, i);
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

fn split_array_elem(s: const u8[:]) -> const u8[:], const u8[:], bool {
    var quote: u8   = 0;
    var esc:   bool = false;
    for i in s.len {
        let b = s[i];
        if esc { esc = false; continue; }
        if quote != 0 {
            if b == '\\' { esc = true; }
            else if b == quote { quote = 0; }
            continue;
        }
        if b == '\'' || b == '"' { quote = b; continue; }
        if b == ',' {
            let head = s[..i];
            let tail = if inc_i64(i) <= s.len { s[inc_i64(i)..] } else { "" };
            return head, tail, true;
        }
    }
    return s, "", false;
}

fn write_lean_array_elem(raw: const u8[:], out: u8[>..]&) {
    let p = trim_ascii_ws(raw);
    guard p.len > 0 else { return; }
    if p[0] == '\'' {
        format_int(out, decode_char_literal(p));
        return;
    }
    if p[0] == '"' {
        write_lean_byte_array_lit(out, p);
        return;
    }
    if (p[0] >= '0' && p[0] <= '9') || p[0] == '-' {
        write_lean_int_lit(out, p);
        return;
    }
    let clean = strip_ns_prefix(p);
    let dot = slice_find(clean, ".");
    if dot > 0 && inc_i64(dot) < clean.len {
        write_lean_ident(out, trim_ascii_ws(clean[..dot]));
        out.append(".");
        write_lean_ident(out, trim_ascii_ws(clean[inc_i64(dot)..]));
        return;
    }
    write_lean_ident(out, clean);
}

fn count_array_elems(raw: const u8[:]) -> i32 {
    var rest = trim_ascii_ws(raw);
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
    name:   const u8[:],
    raw_ty: const u8[:],
    raw:    const u8[:],
    out:    u8[>..]&,
) {
    let t = trim_ascii_ws(raw);
    var rest = t;
    var chunk_idx: i32 = 0;
    var in_chunk:  i32 = 0;
    var opened = false;
    for step in inc_i64(t.len) {
        let part, tail, has_comma = split_array_elem(rest);
        let p = trim_ascii_ws(part);
        if p.len > 0 {
            if !opened {
                out.append("private def ");
                write_lean_ident(out, name);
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
                write_lean_ident(out, name);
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
            write_lean_array_elem(p, out);
            in_chunk = inc_i32(in_chunk);
        }
        if !has_comma { break; }
        rest = tail;
    }
    if opened { out.append("]\n\n"); }
    out.append("def ");
    write_lean_ident(out, name);
    out.append(" : ");
    write_lean_type(raw_ty, out);
    out.append(" := (#[");
    let num_chunks = inc_i32(chunk_idx);
    for ci in num_chunks {
        if ci > 0 { out.append(", "); }
        write_lean_ident(out, name);
        out.append("_c");
        format_int(out, ci);
    }
    out.append("] : Array (");
    write_lean_type(raw_ty, out);
    out.append(")).flatten\n\n");
}

fn write_lean_array_lit(raw: const u8[:], out: u8[>..]&) {
    let t = trim_ascii_ws(raw);
    if t.len == 0 {
        out.append("#[]");
        return;
    }
    let val_p, cnt_p, has_semi = split_at_str(t, ";");
    if has_semi {
        let vp = trim_ascii_ws(val_p);
        let cp = trim_ascii_ws(cnt_p);
        out.append("(Array.replicate ");
        write_lean_int_lit(out, cp);
        out.append(" (");
        if slice_find(vp, "{") >= 0 {
            out.append("default");
        } else {
            write_lean_array_elem(vp, out);
        }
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

fn write_lean_default_expr(raw: const u8[:], out: u8[>..]&) {
    let t = trim_ascii_ws(raw);
    guard slice_starts_with(t, "default<") && slice_ends_with(t, ">()") && t.len > 11 else {
        out.append("default");
        return;
    }
    let ty_s = trim_ascii_ws(t[8..sub_i64(t.len, 3)]);
    let elem_s, is_farr = split_fixed_array_ty(ty_s);
    if is_farr {
        var lb: i64 = -1;
        for i in ty_s.len {
            if ty_s[i] == '[' { lb = i; }
        }
        let dim = if lb >= 0 && inc_i64(lb) < dec_i64(ty_s.len) {
            trim_ascii_ws(ty_s[inc_i64(lb)..dec_i64(ty_s.len)])
        } else {
            "0"
        };
        out.append("(Array.replicate ");
        out.append(dim);
        out.append(" (default : ");
        write_lean_type(elem_s, out);
        out.append("))");
        return;
    }
    out.append("(default : ");
    write_lean_type(ty_s, out);
    out.append(")");
}

fn write_lean_bin_op(out: u8[>..]&, op: u8) {
    if op == TOK_PLUS { out.append(" + "); return; }
    if op == TOK_MINUS { out.append(" - "); return; }
    if op == TOK_MUL { out.append(" * "); return; }
    if op == TOK_EQ { out.append(" == "); return; }
    if op == TOK_NE { out.append(" != "); return; }
    if op == TOK_LT { out.append(" < "); return; }
    if op == TOK_LE { out.append(" <= "); return; }
    if op == TOK_GT { out.append(" > "); return; }
    if op == TOK_GE { out.append(" >= "); return; }
    if op == TOK_ANDAND { out.append(" && "); return; }
    if op == TOK_OROR { out.append(" || "); return; }
    if op == TOK_AMP { out.append(" &&& "); return; }
    if op == TOK_PIPE { out.append(" ||| "); return; }
    if op == TOK_CARET { out.append(" ^^^ "); return; }
    out.append(" + ");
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

fn write_lean_namespace(db: const CompilerDb&, path: const u8[:], ns_override: const u8[:], out: u8[>..]&) {
    let ov = trim_ascii_ws(ns_override);
    if ov.len > 0 {
        out.append(ov);
        return;
    }
    if db.files.len > 0 {
        let decl_ns = trim_ascii_ws(text_of(db, db.files[0].ns_span));
        if decl_ns.len > 0 {
            out.append(decl_ns);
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
