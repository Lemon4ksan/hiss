// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: walk_in_place_ok
// CHECK: walk_in_place_pure_ok
// CHECK: walk_indexed_ok
// CHECK: walk_field_ok
// CHECK: walk_other_field_kept_ok
// CHECK: walk_unwritten_kept_ok
// CHECK: walk_element_growth_kept_ok
// CHECK: walk_grows_skip_ok
// CHECK: walk_shrinks_skip_ok
// CHECK: walk_grows_by_call_skip_ok
// CHECK: walk_limited_grows_skip_ok
// CHECK: walk_element_skip_ok
// CHECK: walk_slice_expr_skip_ok
// CHECK: ref_loop_names_array_skip_ok
// CHECK: ref_loop_len_ok

// A `for` over an array iterates it in place (goose_spec.md §6.5): an
// element is read at its iteration, and a resizable or limited array's
// length before each iteration. Where the body writes the array, hiss reads
// each element at its iteration, over a variable or field path whose
// length the body leaves alone; any other such loop skips the function. A
// `for &x` loop writes its binder back at the end of each iteration, so its
// body may not name the array otherwise.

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
    let set_last = "fn set_last(s: i64[:]) { s[2] = 50; } ";
    let bump = "fn bump(b: i64[>..]&) { b.push(9); } ";
    var src: u8[>..] = [];

    // The body writes the array: each element is read at its iteration.
    check_emit(
        "fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; var t: i64 = 0; for x in xs { xs[2] = 50; t += x; } return t; }",
        "  for _h0 in [0 : (xs).size] do\n    let x := (← Hiss.get xs (Int64.ofNat _h0))\n    xs := (← Hiss.set xs (2) (50))",
        "walk_in_place_ok",
    );
    check_emit(
        "fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; var t: i64 = 0; for x in xs { xs = [7, 8, 9]; t += x; } return t; }",
        "  for _h0 in [0 : (xs).size] do\n    let x := (xs).getD _h0 default\n    xs := #[7, 8, 9]",
        "walk_in_place_pure_ok",
    );
    src.clear(); src.append(set_last); src.append("fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; var t: i64 = 0; for x, i in xs { set_last(xs); t += x * i; } return t; }");
    check_emit(src[..], "    let x := (← Hiss.get xs (Int64.ofNat _h0))\n    let i : Int64 := Int64.ofNat _h0\n", "walk_indexed_ok");
    check_emit(
        "struct P { a: i64[3], n: i64 } fn f() -> i64 { var p = P { a: [1, 2, 3], n: 0 }; var t: i64 = 0; for x in p.a { p.a[2] = 50; t += x; } return t; }",
        "  for _h0 in [0 : (p.a).size] do\n    let x := (← Hiss.get p.a (Int64.ofNat _h0))",
        "walk_field_ok",
    );
    // Not where the body writes another field, nothing, or only grows the
    // array that holds the element walked.
    check_emit(
        "struct P { a: i64[3], n: i64 } fn f() -> i64 { var p = P { a: [1, 2, 3], n: 0 }; for x in p.a { p.n += x; } return p.n; }",
        "  for x in p.a do\n",
        "walk_other_field_kept_ok",
    );
    check_emit(
        "fn f() -> i64 { let xs: i64[3] = [1, 2, 3]; var t: i64 = 0; for x in xs { t += x; } return t; }",
        "  for x in xs do\n",
        "walk_unwritten_kept_ok",
    );
    check_emit(
        "struct G { adj: i64[3][>..] } fn f(g: G&, v: i64) -> i64 { var t: i64 = 0; for x in g.adj[v] { t += x; g.adj.push([x, x, x]); } return t; }",
        "  for x in (← Hiss.get g.adj v) do\n",
        "walk_element_growth_kept_ok",
    );

    // The length read before each iteration: growth adds iterations and
    // shrinking ends them.
    check_skip(
        "fn f() -> i64 { var b: i64[>..] = [1, 2, 3]; var t: i64 = 0; for x in b { if x < 3 { b.push(x + 10); } t += x; } return t; }",
        "-- hiss: skipped f:",
        "for over an array its body grows or shrinks: b (in f)",
        "walk_grows_skip_ok",
    );
    check_skip(
        "fn f() -> i64 { var b: i64[>..] = [1, 2, 3, 4]; var t: i64 = 0; for x in b { t += x; if x == 2 { b.pop(); } } return t; }",
        "-- hiss: skipped f:",
        "for over an array its body grows or shrinks: b (in f)",
        "walk_shrinks_skip_ok",
    );
    src.clear(); src.append(bump); src.append("fn f() -> i64 { var b: i64[>..] = [1, 2, 3]; var t: i64 = 0; for x in b { if t < 3 { bump(b); } t += x; } return t; }");
    check_skip(src[..], "-- hiss: skipped f:", "for over an array its body grows or shrinks: b (in f)", "walk_grows_by_call_skip_ok");
    check_skip(
        "fn f() -> i64 { var l: i64[..8] = [1, 2, 3]; var t: i64 = 0; for x in l { if x < 3 { l.push(x + 10); } t += x; } return t; }",
        "-- hiss: skipped f:",
        "for over an array its body grows or shrinks: l (in f)",
        "walk_limited_grows_skip_ok",
    );
    // An element or a slice expression walked, which the body writes.
    check_skip(
        "struct G { adj: i64[3][>..] } fn f(g: G&, v: i64) -> i64 { var t: i64 = 0; for x in g.adj[v] { t += x; g.adj[v] = [x, x, x]; } return t; }",
        "-- hiss: skipped f:",
        "for over an array its body writes, not a variable or field: g.adj[ (in f)",
        "walk_element_skip_ok",
    );
    check_skip(
        "fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; var t: i64 = 0; for x in xs[1..3] { xs[2] = 50; t += x; } return t; }",
        "-- hiss: skipped f:",
        "for over an array its body writes, not a variable or field: xs (in f)",
        "walk_slice_expr_skip_ok",
    );

    // `for &x` writes `x` back at the end of each iteration.
    check_skip(
        "fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; var t: i64 = 0; for &x in xs { x = 7; t += xs[0]; } return t; }",
        "-- hiss: skipped f:",
        "array named in a for &x loop that writes its binder: xs (in f)",
        "ref_loop_names_array_skip_ok",
    );
    check_emit(
        "fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; for &x in xs { x = x + xs.len; } return xs[0]; }",
        "    x := x + (Hiss.len xs)\n    xs := (xs).set! _h0 x",
        "ref_loop_len_ok",
    );
}
