// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: binary_literal_rejected_ok
// CHECK: number_name_suffix_rejected_ok
// CHECK: number_keyword_suffix_ok
// CHECK: number_else_suffix_ok
// CHECK: u64_max_literal_ok
// CHECK: decimal_literal_range_rejected_ok
// CHECK: hex_literal_range_rejected_ok
// CHECK: tilde_eq_rejected_ok
// CHECK: bang_after_operand_rejected_ok
// CHECK: prefix_operators_ok
// CHECK: char_two_bytes_rejected_ok
// CHECK: char_utf8_rejected_ok
// CHECK: char_quote_ok
// CHECK: string_line_break_rejected_ok
// CHECK: raw_open_line_rejected_ok
// CHECK: raw_margin_rejected_ok
// CHECK: raw_close_line_rejected_ok
// CHECK: raw_open_line_spaces_ok
// CHECK: raw_blank_lines_ok
// CHECK: illegal_char_rejected_ok
// CHECK: illegal_utf8_rejected_ok
// CHECK: type_args_struct_literal_ok
// CHECK: type_args_variant_literal_ok
// CHECK: type_args_in_argument_list_ok
// CHECK: type_args_in_array_literal_ok
// CHECK: keyword_variable_rejected_ok
// CHECK: type_name_variable_rejected_ok
// CHECK: pad_global_rejected_ok
// CHECK: keyword_parameter_rejected_ok
// CHECK: keyword_field_rejected_ok
// CHECK: keyword_variant_rejected_ok
// CHECK: keyword_for_binding_rejected_ok
// CHECK: keyword_operand_rejected_ok
// CHECK: keyword_field_access_rejected_ok
// CHECK: contextual_keyword_names_ok
// CHECK: inline_extern_rejected_ok
// CHECK: extern_inline_rejected_ok
// CHECK: extern_pure_ok
// CHECK: pure_not_extern_rejected_ok
// CHECK: checkfree_extern_rejected_ok
// CHECK: inline_recursive_rejected_ok
// CHECK: nested_extern_rejected_ok
// CHECK: extern_block_member_extern_rejected_ok
// CHECK: extern_block_no_library_rejected_ok
// CHECK: symbol_not_extern_rejected_ok
// CHECK: symbol_twice_rejected_ok
// CHECK: extern_body_rejected_ok
// CHECK: qualifiers_in_order_ok
// CHECK: extern_recursive_ok
// CHECK: checkfree_export_kept_ok
// CHECK: return_from_without_values_ok
// CHECK: return_from_name_ok

// hiss's front end takes what goose takes and reports what goose rejects as
// an error. The verdicts are those of goose v2026.6, the goose hiss's CI
// builds with; a comment says where goose master (55c1b442) differs. A
// construct hiss cannot translate is still skipped: these are errors in the
// source.

import std;
import hiss from "../..";

fn has_sub(s: const u8[:], sub: const u8[:]) -> bool {
    guard sub.len <= s.len else { return false; }
    for i in s.len {
        let tail = s[i..];
        guard sub.len <= tail.len else { return false; }
        if tail[..sub.len] == sub {
            return true;
        }
    }
    return false;
}

// Goose rejects `src`: hiss reports `diag` as an error.
fn check_rejected(src: const u8[:], diag: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source("bad.goose", src, "", out, diags);
    var needle: u8[>..] = [];
    needle.append("hiss: error: ");
    needle.append(diag);
    if clean || !has_sub(diags[..], needle[..]) {
        print(label, " mismatch\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
}

// Goose v2026.6 rejects `src`, where hiss still reads what it can: hiss
// reports `diag` as an error, and writes `needle`.
fn check_rejected_kept(src: const u8[:], diag: const u8[:], needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    hiss::lean_of_source("bad.goose", src, "", out, diags);
    var want: u8[>..] = [];
    want.append("hiss: error: ");
    want.append(diag);
    if !has_sub(diags[..], want[..]) || !has_sub(out[..], needle) {
        print(label, " mismatch\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
}

// Goose accepts `src`: hiss reports no error, and writes `needle`.
fn check_accepted(src: const u8[:], needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    hiss::lean_of_source("good.goose", src, "", out, diags);
    if has_sub(diags[..], "hiss: error:") || !has_sub(out[..], needle) {
        print(label, " mismatch\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
}

// Numbers: decimal and 0x hex, `_` between digits, at most 64 bits. Goose
// has no 0b binary literals: `0b101` is `0` and then the name `b101`.
fn check_numbers() {
    // goose: "';' expected after expression, found 'b101'"
    check_rejected("fn f() -> i64 { return 0b101; }", "invalid numeric literal: Goose has no 0b binary literals", "binary_literal_rejected_ok");
    // goose: "';' expected after expression, found 'ab'"
    check_rejected("fn f() -> i64 { return 12ab; }", "invalid numeric literal", "number_name_suffix_rejected_ok");
    // goose: accepted; a keyword after the digits starts the next token.
    check_accepted("fn f() -> u8 { let v = 1as u8; return v; }", "let v := (1 : UInt8)", "number_keyword_suffix_ok");
    check_accepted("fn f(n: i64) -> i64 { guard n == 0else { return 1; } return 2; }", "def f (n : Int64)", "number_else_suffix_ok");
    check_accepted("fn f() -> u64 { return 18446744073709551615; }", "18446744073709551615", "u64_max_literal_ok");
    // goose: "integer literal too large for 64 bits: 18446744073709551616"
    check_rejected("fn f() -> u64 { return 18446744073709551616; }", "integer literal too large for 64 bits", "decimal_literal_range_rejected_ok");
    // goose: "hex literal too large for 64 bits"
    check_rejected("fn f() -> u64 { return 0x1_0000_0000_0000_0000; }", "hex literal too large for 64 bits", "hex_literal_range_rejected_ok");
}

// `!` and `~` only start an operand (goose_spec.md Appendix D); Goose has
// no `~=`, which is `~` and then `=`.
fn check_operators() {
    // goose: "';' expected after expression, found '~'"
    check_rejected("fn f(x: i64, y: i64) -> bool { return x ~= y; }", "';' expected after expression, found '~'", "tilde_eq_rejected_ok");
    // goose: "';' expected after expression, found '!'"
    check_rejected("fn f(x: bool) -> bool { return x !x; }", "';' expected after expression, found '!'", "bang_after_operand_rejected_ok");
    // goose: accepted.
    check_accepted("fn f(a: bool, b: bool, x: i64) -> bool { return a && !b && x == ~x; }", "def f (a : Bool)", "prefix_operators_ok");
}

// A character literal is one byte, or one escape.
fn check_chars() {
    // goose: "expected closing ' of character literal"
    check_rejected("fn f() -> u8 { return 'ab'; }", "expected closing ' of character literal", "char_two_bytes_rejected_ok");
    check_rejected("fn f() -> u8 { return 'é'; }", "expected closing ' of character literal", "char_utf8_rejected_ok");
    // goose: accepted, 39.
    check_accepted("fn f() -> u8 { return '''; }", "return 39", "char_quote_ok");
}

// A string ends on its line; a """ string spans lines only as goose_spec.md
// §2 says.
fn check_strings() {
    // goose: "unterminated string literal"
    check_rejected("fn f() -> const u8[:] { return \"ab\ncd\"; }", "unterminated string or character literal", "string_line_break_rejected_ok");
    // goose: "a multi-line string's text starts on the line after its opening \"\"\""
    check_rejected("fn f() -> const u8[:] { return \"\"\"ab\ncd\"\"\"; }", "a multi-line string's text starts on the line after its opening \"\"\"", "raw_open_line_rejected_ok");
    // goose: "a line of a multi-line string must start with the indentation of its closing \"\"\""
    check_rejected("fn f() -> const u8[:] { return \"\"\"\n  ab\n x\n  \"\"\"; }", "a line of a multi-line string must start with the indentation of its closing \"\"\"", "raw_margin_rejected_ok");
    // goose: "only indentation may come before the closing \"\"\" of a multi-line string"
    check_rejected("fn f() -> const u8[:] { return \"\"\"\n  ab\n  x\"\"\"; }", "only indentation may come before the closing \"\"\" of a multi-line string", "raw_close_line_rejected_ok");
    // goose: accepted, "ab\n  c": spaces may end the opening line.
    check_accepted("fn f() -> const u8[:] { return \"\"\"   \n    ab\n      c\n    \"\"\"; }", "(#[97, 98, 10, 32, 32, 99] : Array UInt8)", "raw_open_line_spaces_ok");
    // goose: accepted, "ab\n\n\n\n x ": a blank line holds nothing.
    check_accepted("fn f() -> const u8[:] { return \"\"\"\n  ab\n\n \n\t\t\t\n   x \n  \"\"\"; }", "(#[97, 98, 10, 10, 10, 10, 32, 120, 32] : Array UInt8)", "raw_blank_lines_ok");
}

// Outside strings and comments, goose takes ASCII letters, digits, spaces
// and its punctuation only.
fn check_characters() {
    // goose: "illegal character: '@' (64)"
    check_rejected("fn f() -> i64 { return 1 @ 2; }", "illegal character: '@'", "illegal_char_rejected_ok");
    // goose: "illegal character: 'é' (U+00E9)"
    check_rejected("fn f() -> i64 { let é = 1; return 2; }", "illegal character: byte 0xc3", "illegal_utf8_rejected_ok");
}

// `f<` begins type arguments where `>` is followed by `(`, `{` or `.` and a
// name (goose's TryParseTyArgs); a comma between them splits no list.
fn check_type_args() {
    // goose: accepted. hiss declares no instance of a generic struct, and
    // skips the literal.
    check_accepted("struct S<T> { a: T }\nfn f() -> i64 { let s = S<i64> { a: 1 }; return 2; }", "struct literal S<i64>: unknown type (good.goose:2:", "type_args_struct_literal_ok");
    check_accepted("enum E<T> { A { x: T }, B }\nfn f() -> i64 { let e = E<i64>.A { x: 3 }; return 1; }", "struct literal E<i64>.A: unknown type (good.goose:2:", "type_args_variant_literal_ok");
    // goose: accepted, 4.
    check_accepted("fn pick<A, B>(a: A, b: B) -> A { return a; }\nfn add(x: i64, y: i64) -> i64 { return x + y; }\nfn f() -> i64 { return add(pick<i64, u8>(1, 2), 3); }", "return add (pick__i64_u8 1 2) 3", "type_args_in_argument_list_ok");
    // goose: accepted, 12.
    check_accepted("fn pick<A, B>(a: A, b: B) -> A { return a; }\nfn g() -> i64 { let xs = [pick<i64, u8>(5, 6), 7]; return xs[0] + xs[1]; }", "let xs := #[pick__i64_u8 5 6, 7]", "type_args_in_array_literal_ok");
}

// `type`, `simd`, `reusable`, `block`, `pad` and the primitive type names
// are goose keywords, never names. A word goose reads as a keyword only in
// its place (`inline`, `from`, `yield`, `root`, ...) is a name elsewhere.
fn check_keyword_names() {
    // goose: "expected identifier in variable declaration, found 'type'"
    check_rejected("fn f() -> i64 { let type = 1; return 2; }", "expected identifier in variable declaration, found 'type'", "keyword_variable_rejected_ok");
    // goose: "expected identifier in variable declaration, found 'i64'"
    check_rejected("fn f() -> i64 { let a, i64 = g(); return a; }\nfn g() -> i64, i64 { return 1, 2; }", "expected identifier in variable declaration, found 'i64'", "type_name_variable_rejected_ok");
    // goose: "expected identifier in global declaration, found 'pad'"
    check_rejected("let pad = 1;", "expected identifier in global declaration, found 'pad'", "pad_global_rejected_ok");
    // goose: "expected identifier in parameter list, found 'simd'"
    check_rejected("fn f(simd: i64) -> i64 { return 1; }", "expected identifier in parameter list, found 'simd'", "keyword_parameter_rejected_ok");
    // goose: "expected identifier in struct body, found 'block'"
    check_rejected("struct S { block: i64 }", "expected identifier in struct body, found 'block'", "keyword_field_rejected_ok");
    // goose: "expected identifier in enum variant, found 'reusable'"
    check_rejected("enum E { A, reusable }", "expected identifier in enum variant, found 'reusable'", "keyword_variant_rejected_ok");
    // goose: "expected identifier in for binding, found 'type'"
    check_rejected("fn f(xs: const i64[:]) -> i64 { for type in xs { } return 1; }", "expected identifier in for binding, found 'type'", "keyword_for_binding_rejected_ok");
    // goose: "expression expected, found 'type'"
    check_rejected("fn f() -> i64 { return type; }", "expression expected, found 'type'", "keyword_operand_rejected_ok");
    // goose: "expected identifier in field access, found 'type'"
    check_rejected("struct S { a: i64 }\nfn f(s: S) -> i64 { return s.type; }", "expected identifier in field access, found 'type'", "keyword_field_access_rejected_ok");
    // goose: accepted.
    check_accepted("fn f() -> i64 { let inline = 1; let from = 2; let root = 3; let yield = 4; let linear = 5; return inline + from + root + yield + linear; }", "def f : Int64", "contextual_keyword_names_ok");
}

// A function's qualifiers in goose v2026.6's order (deprecated, checkfree,
// trusted, export or extern, trusted, checkfree, simd, inline, recursive,
// coro, then fn or thread_fn), and the combinations goose takes, with
// goose's words for the others.
fn check_qualifiers() {
    // goose: "top-level declaration expected, found 'inline'"
    check_rejected("inline extern fn puts(s: const u8[:]) -> i32;", "top-level declaration expected, found 'inline'", "inline_extern_rejected_ok");
    // goose: "extern fn cannot be inline: it has no body to copy"
    check_rejected("extern inline fn puts(s: const u8[:]) -> i32;", "extern fn cannot be inline: it has no body to copy", "extern_inline_rejected_ok");
    // goose v2026.6: "expected 'fn' in function declaration, found 'pure'";
    // goose master takes `pure` before an extern's `fn`, and so does hiss,
    // which declares such a function opaque (tests/lean/externs.goose).
    check_accepted("extern pure fn abs(x: i32) -> i32;", "noncomputable opaque abs : Int32 → Int32", "extern_pure_ok");
    // goose: "expected 'fn' in function declaration, found 'pure'": `pure`
    // is for an extern's declaration only.
    check_rejected("recursive pure fn f() -> i64 { return 1; }", "expected 'fn' in function declaration, found 'pure'", "pure_not_extern_rejected_ok");
    // goose: "extern fn cannot be checkfree: it has no body to check"
    check_rejected("checkfree extern fn f() -> i64;", "extern fn cannot be checkfree: it has no body to check", "checkfree_extern_rejected_ok");
    // goose: "recursive fn cannot be inline"
    check_rejected("inline recursive fn f() -> i64 { return 1; }", "recursive fn cannot be inline", "inline_recursive_rejected_ok");
    // goose: "extern fn must be declared at top level"
    check_rejected("fn g() -> i64 { extern fn h() -> i64; return 1; }", "extern fn must be declared at top level", "nested_extern_rejected_ok");
    // goose: "a declaration in an extern block is written without extern: ..."
    check_rejected("extern \"libm\" { extern fn sqrtl(x: f64) -> f64; }", "a declaration in an extern block is written without extern: the block's extern covers it", "extern_block_member_extern_rejected_ok");
    // goose: "an extern block names the library it binds from: extern \"lib\" {"
    check_rejected("extern { fn sqrtl(x: f64) -> f64; }", "an extern block names the library it binds from: extern \"lib\" {", "extern_block_no_library_rejected_ok");
    // goose: "only an extern fn takes a symbol after its signature: = \"symbol\" (§7.10)"
    check_rejected("fn abs(x: i32) -> i32 = \"c_abs\";", "only an extern fn takes a symbol after its signature: = \"symbol\" (§7.10)", "symbol_not_extern_rejected_ok");
    // goose: "extern fn f names its symbol twice, as \"a\" and \"b\": write only = \"b\""
    check_rejected("extern \"a\" fn f() = \"b\";", "extern fn f names its symbol twice, as \"a\" and \"b\": write only = \"b\"", "symbol_twice_rejected_ok");
    // goose: "expected ';' in extern declaration, found '{'"
    check_rejected("extern fn f() -> i32 { return 0; }", "expected ';' in extern declaration, found '{'", "extern_body_rejected_ok");
    // goose: accepted.
    check_accepted("deprecated \"old\" checkfree trusted simd recursive fn f() -> i64 { return 1; }", "def f : Int64", "qualifiers_in_order_ok");
    check_accepted("extern recursive fn f() -> i64;\nfn g() -> i64 { return 1; }", "def g : Int64", "extern_recursive_ok");
    // goose: "top-level declaration expected, found 'checkfree'"; goose
    // master takes checkfree before export. hiss still translates the
    // function.
    check_rejected_kept("checkfree export fn a(x: i64) -> i64 { return x; }", "top-level declaration expected, found 'checkfree'", "def a (x : Int64) : Int64", "checkfree_export_kept_ok");
}

// `return from f;` leaves f without values; `from` before anything but a
// function's name is a name.
fn check_return_from() {
    // goose: accepted. hiss skips a return from a function, as it did for
    // one with values, rather than taking `from h` for a name.
    check_accepted("fn h(x: i64) { if x > 0 { return from h; } }", "return ... from target", "return_from_without_values_ok");
    // goose: accepted.
    check_accepted("fn p(from: i64) -> i64 { return from; }\nfn q(from: i64) -> i64 { return from + 1; }", "def q", "return_from_name_ok");
}

fn main() {
    check_numbers();
    check_operators();
    check_chars();
    check_strings();
    check_characters();
    check_type_args();
    check_keyword_names();
    check_qualifiers();
    check_return_from();
}
