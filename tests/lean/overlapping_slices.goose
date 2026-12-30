// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: annotated_slice_skip_ok
// CHECK: rebound_slice_skip_ok
// CHECK: param_slice_skip_ok
// CHECK: field_slice_skip_ok
// CHECK: growable_slice_skip_ok
// CHECK: reference_local_skip_ok
// CHECK: reference_field_skip_ok
// CHECK: holder_skip_ok
// CHECK: holder_copy_skip_ok
// CHECK: results_skip_ok
// CHECK: callee_holder_skip_ok
// CHECK: whole_slice_overlap_skip_ok
// CHECK: other_array_kept_ok
// CHECK: caller_params_kept_ok
// CHECK: reads_only_kept_ok
// CHECK: const_holder_kept_ok
// CHECK: slice_result_kept_ok
// CHECK: whole_slice_arg_ok
// CHECK: whole_slice_growable_ok
// CHECK: distinct_translated_ok
// CHECK: distinct_same_storage_skip_ok
// CHECK: distinct_local_skip_ok
// CHECK: distinct_fields_skip_ok
// CHECK: distinct_ranges_skip_ok
// CHECK: distinct_caller_params_skip_ok
// CHECK: distinct_caller_distinct_ok
// CHECK: distinct_apart_ok
// CHECK: distinct_value_skip_ok

// Goose has no exclusivity rule (goose_spec.md §9.1): a callee that writes
// one argument changes what another reads where the two overlap. hiss
// passes each argument as a value of its own, which means what Goose means
// only where they do not, so a call that may hand a callee writing one
// argument another reaching the same storage skips the function, the two
// arguments named. What an argument reaches is followed through slice and
// reference locals, locals holding slices (copied, or stored in by a
// callee), names bound together to one call's results and `for` binders.
// A function's own parameters are apart: its callers are checked in turn.
//
// `distinct` (goose v2026.7, §7.1) promises that no other argument reaches
// a parameter's storage, which goose checks at every call: by variable, and
// for two parameters of the caller, one of them `distinct` there. hiss
// checks the same and translates the function as it would without it.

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

fn check_emit(src: const u8[:], needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source("inline.goose", src, "", out, diags);
    if !clean {
        print(label, " skipped unexpectedly\n", diags[..], "\n", out[..]);
        exit(1);
    }
    if !has_sub(out[..], needle) {
        print(label, " missing: ", needle, "\nOUT:\n", out[..]);
        exit(1);
    }
    print(label);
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
    let put = "fn put(dst: u8[:], src: const u8[:]) { dst[0] = 9; dst[1] = src[0]; } ";
    let grow = "fn grow(xs: u8[>..]&, ys: const u8[:]) { xs[0] = 9; xs.push(ys[0]); } ";
    let fp = "struct P { data: u8[5], other: u8[5] } fn fp(p: P&, src: const u8[:]) { p.data[0] = 9; p.data[1] = src[0]; } ";
    let xor = "fn xor_into(dst: distinct u8[:], src: const u8[:]) { for i in dst.len { dst[i] = dst[i] ^ src[i]; } } ";
    let sum2 = "fn sum2(a: distinct const u8[:], b: const u8[:]) -> i64 { return a[0] * 10 + b[0]; } ";
    var src: u8[>..] = [];

    // A local naming the array another argument writes: an annotated
    // slice, a slice variable assigned one, a slice of a parameter, a field
    // viewed, a growable array's slice, a reference, a reference's field.
    src.clear(); src.append(put); src.append("fn f() -> u8 { var buf: u8[5] = [1, 2, 3, 4, 5]; let s: const u8[:] = buf; put(buf, s); return buf[1]; }");
    check_skip(src[..], "-- hiss: skipped f:", "arguments that may overlap, one written by the callee: buf and s (in f)", "annotated_slice_skip_ok");
    src.clear(); src.append(put); src.append("fn f() -> u8 { var buf: u8[5] = [1, 2, 3, 4, 5]; var other: u8[2] = [7, 7]; var s: const u8[:] = other; s = buf[0..4]; put(buf, s); return buf[1]; }");
    check_skip(src[..], "-- hiss: skipped f:", "arguments that may overlap, one written by the callee: buf and s (in f)", "rebound_slice_skip_ok");
    src.clear(); src.append(put); src.append("fn f(a: u8[:]) { let s: const u8[:] = a; put(a, s); }");
    check_skip(src[..], "-- hiss: skipped f:", "arguments that may overlap, one written by the callee: a and s (in f)", "param_slice_skip_ok");
    src.clear(); src.append(fp); src.append("fn f() -> u8 { var p = P { data: [1, 2, 3, 4, 5], other: [6, 7, 8, 9, 0] }; let d: const u8[:] = p.data; fp(p, d); return p.data[1]; }");
    check_skip(src[..], "-- hiss: skipped f:", "arguments that may overlap, one written by the callee: p and d (in f)", "field_slice_skip_ok");
    src.clear(); src.append(grow); src.append("fn f() -> i64 { var b: u8[>..] = [1, 2, 3]; let v: const u8[:] = b; grow(b, v); return b.len; }");
    check_skip(src[..], "-- hiss: skipped f:", "arguments that may overlap, one written by the callee: b and v (in f)", "growable_slice_skip_ok");
    src.clear(); src.append(grow); src.append("fn f() -> i64 { var b: u8[>..] = [1, 2, 3]; let w = b; grow(b, w); return b.len; }");
    check_skip(src[..], "-- hiss: skipped f:", "arguments that may overlap, one written by the callee: b and w (in f)", "reference_local_skip_ok");
    src.clear(); src.append(fp); src.append("fn f() -> u8 { var p = P { data: [1, 2, 3, 4, 5], other: [6, 7, 8, 9, 0] }; let r = &p; fp(p, r.data); return p.data[1]; }");
    check_skip(src[..], "-- hiss: skipped f:", "arguments that may overlap, one written by the callee: p and r.data (in f)", "reference_field_skip_ok");
    // A local holding a slice of the array, written through by the callee.
    check_skip(
        "struct Buf { data: u8[:] } fn wr(b: Buf&, a: u8[:]) { b.data[0] = 9; a[1] = b.data[0] + 1; } fn f() -> u8 { var arr: u8[5] = [1, 2, 3, 4, 5]; var b = Buf { data: arr[..] }; wr(b, arr); return arr[1]; }",
        "-- hiss: skipped f:",
        "arguments that may overlap, one written by the callee: b and arr (in f)",
        "holder_skip_ok",
    );
    // A copy of a local holding a slice, and a slice bound with another
    // result of one call.
    src.clear(); src.append(put); src.append("struct V { s: const u8[:] } fn f() -> u8 { var buf: u8[5] = [1, 2, 3, 4, 5]; let h = V { s: buf[..] }; let w = h; put(buf, w.s); return buf[1]; }");
    check_skip(src[..], "-- hiss: skipped f:", "arguments that may overlap, one written by the callee: buf and w.s (in f)", "holder_copy_skip_ok");
    src.clear(); src.append(put); src.append("fn split(xs: const u8[:]) -> const u8[:], i64 { return xs[0..2], 2; } fn f() -> u8 { var buf: u8[5] = [1, 2, 3, 4, 5]; let s, n = split(buf); put(buf, s); return buf[1]; }");
    check_skip(src[..], "-- hiss: skipped f:", "arguments that may overlap, one written by the callee: buf and s (in f)", "results_skip_ok");
    // A local a callee has stored a slice of the array in.
    check_skip(
        "struct Tok { text: const u8[:], n: i64 } fn store(out: Tok[>..]&, src: const u8[:]) { out.push(Tok { text: src, n: 0 }); } fn rd(out: Tok[>..]&, dst: u8[:]) -> u8 { dst[0] = 9; return out[0].text[0]; } fn f() -> u8 { var buf: u8[3] = [1, 2, 3]; var out: Tok[>..] = []; store(out, buf); return rd(out, buf); }",
        "-- hiss: skipped f:",
        "arguments that may overlap, one written by the callee: buf and out (in f)",
        "callee_holder_skip_ok",
    );
    src.clear(); src.append(put); src.append("fn f() -> u8 { var buf: u8[5] = [1, 2, 3, 4, 5]; put(buf[..], buf[3..]); return buf[1]; }");
    check_skip(src[..], "-- hiss: skipped f:", "arguments that may overlap, one written by the callee: buf and buf[3..] (in f)", "whole_slice_overlap_skip_ok");

    // Apart: two arrays; the caller's own parameters, whose callers are
    // checked; arguments only read; a local holding `const` slices of the
    // array (a write through it reaches none); a slice a callee returns,
    // which views no growable buffer it writes.
    src.clear(); src.append(put); src.append("fn f() -> u8 { var buf: u8[5] = [1, 2, 3, 4, 5]; var other: u8[2] = [7, 8]; put(buf, other); return buf[1]; }");
    check_emit(src[..], "  let _h0 ← put buf other\n  buf := _h0\n", "other_array_kept_ok");
    src.clear(); src.append(put); src.append("fn f(a: u8[:], b: const u8[:]) { put(a, b); }");
    check_emit(src[..], "  let _h0 ← put a b\n  a := _h0\n", "caller_params_kept_ok");
    check_emit(
        "fn sum(a: const u8[:], b: const u8[:]) -> i64 { return a[0] * 10 + b[0]; } fn f() -> i64 { var buf: u8[3] = [1, 2, 3]; return sum(buf, buf[1..]); }",
        "  return (← sum buf (← Hiss.slice buf 1 (Hiss.len buf)))\n",
        "reads_only_kept_ok",
    );
    check_emit(
        "struct Tok { text: const u8[:], n: i64 } fn add(out: Tok[>..]&, src: const u8[:]) { out.push(Tok { text: src[..1], n: src.len }); } fn f(src: const u8[:]) -> i64 { var out: Tok[>..] = []; out.push(Tok { text: src[..1], n: 0 }); add(out, src[1..]); return out.len; }",
        "  let _h0 ← add out (← Hiss.slice src 1 (Hiss.len src))\n",
        "const_holder_kept_ok",
    );
    check_emit(
        "fn rest(out: u8[>..]&, src: const u8[:]) -> const u8[:] { out.push(src[0]); return src[1..]; } fn f(out: u8[>..]&, src: const u8[:]) { var s = src; s = rest(out, s); s = rest(out, s); }",
        "  let (_h3, _h2) ← rest out s\n  out := _h2\n  s := _h3\n",
        "slice_result_kept_ok",
    );

    // A whole slice `a[..]` given to a mutable slice parameter is `a`.
    src.clear(); src.append(put); src.append("fn f() -> u8 { var buf: u8[5] = [1, 2, 3, 4, 5]; var other: u8[2] = [7, 8]; put(buf[..], other); return buf[1]; }");
    check_emit(src[..], "  let _h0 ← put buf other\n  buf := _h0\n", "whole_slice_arg_ok");
    src.clear(); src.append(put); src.append("fn f() -> i64 { var b: u8[>..] = [1, 2, 3]; var other: u8[2] = [7, 8]; put(b[..], other[..]); return b.len; }");
    check_emit(src[..], "  let _h0 ← put b (← Hiss.slice other 0 (Hiss.len other))\n  b := _h0\n", "whole_slice_growable_ok");

    // `distinct`: translated as without it, and checked at each call as
    // goose v2026.7 checks it.
    src.clear(); src.append(xor); src.append("fn f() -> u8 { var buf: u8[4] = [1, 2, 3, 4]; var key: u8[4] = [1, 1, 1, 1]; xor_into(buf, key); return buf[1]; }");
    check_emit(src[..], "def xor_into (dst : Array UInt8) (src : Array UInt8) : Res (Array UInt8) := do\n", "distinct_translated_ok");
    src.clear(); src.append(xor); src.append("fn f(a: u8[:]) { xor_into(a, a); }");
    check_skip(src[..], "-- hiss: skipped f:", "distinct parameter given storage another argument reaches: a and a (in f)", "distinct_same_storage_skip_ok");
    src.clear(); src.append(xor); src.append("fn f() -> u8 { var b: u8[>..] = [1, 2, 3, 4]; let w = b; xor_into(b, w); return b[1]; }");
    check_skip(src[..], "-- hiss: skipped f:", "distinct parameter given storage another argument reaches: b and w (in f)", "distinct_local_skip_ok");
    src.clear(); src.append(sum2); src.append("struct P { a: u8[4], b: u8[4] } fn f() -> i64 { var p = P { a: [1, 2, 3, 4], b: [5, 6, 7, 8] }; return sum2(p.a, p.b); }");
    check_skip(src[..], "-- hiss: skipped f:", "distinct parameter given storage another argument reaches: p.a and p.b (in f)", "distinct_fields_skip_ok");
    src.clear(); src.append(sum2); src.append("fn f() -> i64 { var buf: u8[4] = [1, 2, 3, 4]; return sum2(buf[0..2], buf[2..4]); }");
    check_skip(src[..], "-- hiss: skipped f:", "distinct parameter given storage another argument reaches: buf[0..2] and buf[2..4] (in f)", "distinct_ranges_skip_ok");
    src.clear(); src.append(xor); src.append("fn f(a: u8[:], b: const u8[:]) { let s = b[1..]; xor_into(a, s); }");
    check_skip(src[..], "-- hiss: skipped f:", "distinct parameter given two parameters of the caller, neither distinct: a and s (in f)", "distinct_caller_params_skip_ok");
    src.clear(); src.append(xor); src.append("fn f(a: distinct u8[:], b: const u8[:]) { let s = b[1..]; xor_into(a, s); }");
    check_emit(src[..], "def f (a : Array UInt8) (b : Array UInt8) : Res (Array UInt8) := do\n", "distinct_caller_distinct_ok");
    src.clear(); src.append(sum2); src.append("fn f() -> i64 { var buf: u8[4] = [1, 2, 3, 4]; var o: u8[4] = [5, 6, 7, 8]; return sum2(buf, o); }");
    check_emit(src[..], "  return (← sum2 buf o)\n", "distinct_apart_ok");
    check_skip(
        "fn f(n: distinct i64) -> i64 { return n * 2; }",
        "-- hiss: skipped f:",
        "distinct parameter whose type holds no reference or slice: n (in f)",
        "distinct_value_skip_ok",
    );
}
