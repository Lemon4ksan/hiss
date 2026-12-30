// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: extern_skip_ok
// CHECK: io_skip_ok
// CHECK: unknown_skip_ok
// CHECK: multiline_skip_reason_ok
// CHECK: rec_skip_ok
// CHECK: defer_skip_ok
// CHECK: caller_skip_ok
// CHECK: nonscalar_const_skip_ok
// CHECK: signed_clz_skip_ok
// CHECK: mut_byte_slice_ret_skip_ok
// CHECK: mut_i32_slice_ret_skip_ok
// CHECK: byte_buf_slice_ret_skip_ok
// CHECK: two_struct_mut_ref_skip_ok
// CHECK: struct_ref_field_skip_ok
// CHECK: subslice_alias_write_skip_ok
// CHECK: for_binder_mut_skip_ok
// CHECK: alias_two_scalar_ref_skip_ok
// CHECK: alias_struct_val_skip_ok
// CHECK: alias_buf_slice_skip_ok
// CHECK: non_ident_mut_ref_skip_ok
// CHECK: immut_mut_ref_skip_ok
// CHECK: nested_field_assign_skip_ok
// CHECK: compound_index_assign_skip_ok
// CHECK: immut_field_assign_skip_ok
// CHECK: unres_qual_skip_ok
// CHECK: buf_cap_skip_ok
// CHECK: global_var_skip_ok
// CHECK: overload_ambiguous_skip_ok
// CHECK: unknown_ident_skip_ok
// CHECK: mut_ref_widen_float_skip_ok
// CHECK: overload_widening_ambiguous_skip_ok
// CHECK: overload_missing_arg_match_skip_ok
// CHECK: bounded_unknown_cap_skip_ok
// CHECK: match_unres_qual_skip_ok
// CHECK: match_unknown_const_skip_ok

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

fn check_skip(src: const u8[:], out_needle: const u8[:], diag_needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source("bad.goose", src, "", out, diags);
    if clean {
        print(label, " unexpectedly clean\n", out[..]);
        exit(1);
    }
    if !has_sub(out[..], out_needle) || !has_sub(diags[..], diag_needle) {
        print(label, " mismatch\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
}

fn main() {
    check_skip(
        "extern fn ext_f(x: i32) -> i32 = \"c_ext_f\"; fn caller(x: i32) -> i32 { return ext_f(x); }",
        "-- hiss: skipped ext_f: unsupported extern fn",
        "extern fn",
        "extern_skip_ok",
    );
    check_skip(
        "fn g(x: i32) { print(x); }",
        "-- hiss: skipped g: unsupported io builtin (use --io) print",
        "io builtin (use --io) print",
        "io_skip_ok",
    );
    check_skip(
        "fn g(x: i32) { missing_fn(x); }",
        "-- hiss: skipped g: unsupported call to unknown or stdlib fn missing_fn",
        "call to unknown or stdlib fn missing_fn",
        "unknown_skip_ok",
    );
    // A reason quoting source over two lines stays one comment line.
    check_skip(
        "fn twice<F>(out: u8[>..]&) { out.append(F()); }\nfn slash(out: u8[>..]&) { out.push('/'); }\nfn build() -> i64 {\n    var fv: u8[>..] = [];\n    twice(fv) { \"ab\" }\n    slash(fv);\n    return fv.len;\n}\n",
        "-- hiss: skipped build: unsupported call to unknown or stdlib fn twice(fv) { \"ab\" } slash (bad.goose:5:5)\nimport Hiss",
        "call to unknown or stdlib fn twice(fv) { \"ab\" } slash (in build)",
        "multiline_skip_reason_ok",
    );
    check_skip(
        "fn a() { b(); } fn b() { a(); }",
        "-- hiss: skipped a: unsupported recursion or call cycle",
        "recursion or call cycle",
        "rec_skip_ok",
    );
    check_skip(
        "fn h(x: i32) -> i32 { defer { return 0; }; return x; }",
        "-- hiss: skipped h: unsupported defer statement",
        "defer statement",
        "defer_skip_ok",
    );
    check_skip(
        "fn bad(x: i32) { print(x); } fn ok_caller(x: i32) -> i32 { bad(x); return x; }",
        "-- hiss: skipped ok_caller: unsupported calls skipped fn bad",
        "calls skipped fn bad",
        "caller_skip_ok",
    );
    check_skip(
        "const HEX: const u8[:] = \"0123\"; fn f(i: i64) -> u8 { return HEX[i]; }",
        "-- hiss: skipped f: unsupported non-scalar const",
        "non-scalar const",
        "nonscalar_const_skip_ok",
    );
    check_skip(
        "fn f(x: i32) -> i64 { return clz(x); }",
        "-- hiss: skipped f: unsupported call to unknown or stdlib fn clz",
        "call to unknown or stdlib fn clz",
        "signed_clz_skip_ok",
    );
    check_skip(
        "fn f(s: const u8[:]) -> u8[:] { return s; }",
        "-- hiss: skipped f: unsupported unsupported return type",
        "unsupported return type",
        "mut_byte_slice_ret_skip_ok",
    );
    check_skip(
        "fn f(s: const i32[:]) -> i32[:] { return s; }",
        "-- hiss: skipped f: unsupported unsupported return type",
        "unsupported return type",
        "mut_i32_slice_ret_skip_ok",
    );
    check_skip(
        "fn f(out: u8[>..]&, s: const u8[:]) -> const u8[:] { out.push(0); return out[..]; }",
        "-- hiss: skipped f: unsupported slice return with mutable buffer param",
        "slice return with mutable buffer param",
        "byte_buf_slice_ret_skip_ok",
    );
    check_skip(
        "struct S { x: i32 = 0, } fn f(a: S&, b: S&) { a.x = b.x; }",
        "-- hiss: skipped f: unsupported multiple mutable struct& parameters",
        "multiple mutable struct& parameters",
        "two_struct_mut_ref_skip_ok",
    );
    check_skip(
        "struct Bad { p: i32&, } fn f(b: Bad&) { }",
        "-- hiss: skipped f: unsupported unsupported parameter type",
        "unsupported parameter type",
        "struct_ref_field_skip_ok",
    );
    check_skip(
        "fn f(dst: u8[:]) { let s = dst[0..1]; s[0] = 1; }",
        "-- hiss: skipped f: unsupported field or index assignment",
        "field or index assignment",
        "subslice_alias_write_skip_ok",
    );
    check_skip(
        "fn f(xs: const u8[:]) { for x in xs { x = 1; } }",
        "-- hiss: skipped f: unsupported assignment to immutable or loop binding",
        "assignment to immutable or loop binding",
        "for_binder_mut_skip_ok",
    );
    check_skip(
        "fn inc2(a: i64&, b: i64&) { a += 1; b += 1; } fn caller(x: i64) { var v = x; inc2(v, v); }",
        "-- hiss: skipped caller: unsupported arguments that may overlap, one written by the callee: v and v",
        "arguments that may overlap, one written by the callee: v and v",
        "alias_two_scalar_ref_skip_ok",
    );
    check_skip(
        "struct S { x: i32 = 0, } fn copy_x(a: S&, b: S) { a.x = b.x; } fn caller() { var s = S { .. }; copy_x(s, s); }",
        "-- hiss: skipped caller: unsupported arguments that may overlap, one written by the callee: s and s",
        "arguments that may overlap, one written by the callee: s and s",
        "alias_struct_val_skip_ok",
    );
    check_skip(
        "fn feed(out: u8[>..]&, src: const u8[:]) { out.append(src); } fn caller(out: u8[>..]&) { feed(out, out[..]); }",
        "-- hiss: skipped caller: unsupported arguments that may overlap, one written by the callee: out and out[..]",
        "arguments that may overlap, one written by the callee: out and out[..]",
        "alias_buf_slice_skip_ok",
    );
    check_skip(
        "struct S { x: i32 = 0, } fn bump(v: i32&) { v += 1; } fn caller(s: S&) { bump(s.x); }",
        "-- hiss: skipped caller: unsupported non-identifier mutable ref argument",
        "non-identifier mutable ref argument",
        "non_ident_mut_ref_skip_ok",
    );
    check_skip(
        "struct S { x: i32 = 0, } fn bump(s: S&) { s.x += 1; } fn caller() { let s = S { .. }; bump(s); }",
        "-- hiss: skipped caller: unsupported immutable mutable ref argument",
        "immutable mutable ref argument",
        "immut_mut_ref_skip_ok",
    );
    check_skip(
        "struct Inner { v: i32 = 0, } struct Outer { inn: Inner, } fn f(o: Outer&) { o.inn.v = 1; }",
        "-- hiss: skipped f: unsupported field or index assignment",
        "field or index assignment",
        "nested_field_assign_skip_ok",
    );
    check_skip(
        "fn f(out: u8[>..]&) { out[0] += 1; }",
        "-- hiss: skipped f: unsupported field or index assignment",
        "field or index assignment",
        "compound_index_assign_skip_ok",
    );
    check_skip(
        "struct S { x: i32 = 0, } fn f(s: S) { s.x = 1; }",
        "-- hiss: skipped f: unsupported field or index assignment",
        "field or index assignment",
        "immut_field_assign_skip_ok",
    );
    check_skip(
        "fn f(fmt: u32) -> bool { return fmt == ext::TEXTURE_FORMAT_R8; }",
        "-- hiss: skipped f: unsupported unresolved qualified symbol",
        "unresolved qualified symbol",
        "unres_qual_skip_ok",
    );
    check_skip(
        "fn f(buf: u8[>..]&, n: i64) -> bool { return n <= buf.cap; }",
        "-- hiss: skipped f: unsupported slice or buffer .cap",
        "slice or buffer .cap",
        "buf_cap_skip_ok",
    );
    check_skip(
        "var g_seq: u32 = 0; fn f() -> u32 { g_seq += 1; return g_seq; }",
        "-- hiss: skipped f: unsupported assignment to immutable or loop binding",
        "assignment to immutable or loop binding",
        "global_var_skip_ok",
    );
    check_skip(
        "fn w(x: u32) -> i64 { return 32; } fn w(x: u64) -> i64 { return 64; } fn f() -> i64 { return w(7); }",
        "-- hiss: skipped f: unsupported overload the argument types do not pick: w",
        "overload the argument types do not pick",
        "overload_ambiguous_skip_ok",
    );
    check_skip(
        "fn f(x: i64) -> i64 { let y = x + 1; return y + OTHER_MODULE_CONST; }",
        "-- hiss: skipped f: unsupported unknown identifier OTHER_MODULE_CONST",
        "unknown identifier OTHER_MODULE_CONST",
        "unknown_ident_skip_ok",
    );
    check_skip(
        "fn geti(c: i64&) -> i32 { c += 1; return 7; } fn use_f(c: i64&) -> f64 { let x: f64 = geti(c); return x; }",
        "-- hiss: skipped use_f: unsupported float widening on mut-ref call",
        "float widening on mut-ref call",
        "mut_ref_widen_float_skip_ok",
    );
    check_skip(
        "fn w(x: u32) -> i64 { return 32; } fn w(x: i32) -> i64 { return 64; } fn f(a: u8) -> i64 { return w(a); }",
        "-- hiss: skipped f: unsupported overload the argument types do not pick: w",
        "overload the argument types do not pick",
        "overload_widening_ambiguous_skip_ok",
    );
    check_skip(
        "struct A { v: i64 = 0, } struct B { v: i64 = 0, } struct C { v: i64 = 0, } fn h(x: const A&) -> i64 { return x.v; } fn h(x: const B&) -> i64 { return x.v; } fn f(c: const C&) -> i64 { return h(c); }",
        "-- hiss: skipped f: unsupported overload the argument types do not pick: h",
        "overload the argument types do not pick",
        "overload_missing_arg_match_skip_ok",
    );
    check_skip(
        "fn f(d: u8[..]&, v: const u8[:]) { d.append(v); }",
        "-- hiss: skipped f: unsupported growing a bounded buffer of unknown capacity",
        "growing a bounded buffer of unknown capacity",
        "bounded_unknown_cap_skip_ok",
    );
    check_skip(
        "fn f(e: i64) -> i64 { match e { other::ERR_X => 1, _ => 0, } }",
        "-- hiss: skipped f: unsupported unresolved qualified symbol",
        "unresolved qualified symbol",
        "match_unres_qual_skip_ok",
    );
    check_skip(
        "fn f(e: i64) -> i64 { return match e { RED, -GREEN..0 => 1, _ => 0, }; }",
        "-- hiss: skipped f: unsupported unknown identifier RED",
        "unknown identifier RED",
        "match_unknown_const_skip_ok",
    );
}
