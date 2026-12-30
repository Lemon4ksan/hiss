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
// CHECK: view_binding_ok
// CHECK: view_whole_ok
// CHECK: view_sub_ok
// CHECK: view_rebound_ok
// CHECK: view_operand_held_ok
// CHECK: view_walked_ok
// CHECK: view_unread_copy_ok
// CHECK: view_exit_copy_ok
// CHECK: reference_ok
// CHECK: addr_value_ok
// CHECK: value_view_skip_ok
// CHECK: branch_view_skip_ok
// CHECK: limited_shrink_skip_ok
// CHECK: redeclared_skip_ok
// CHECK: two_places_skip_ok
// CHECK: repointed_skip_ok
// CHECK: ref_element_skip_ok
// CHECK: ref_slice_var_skip_ok
// CHECK: holder_written_skip_ok
// CHECK: holder_through_skip_ok
// CHECK: value_param_skip_ok
// CHECK: field_copy_skip_ok
// CHECK: whole_view_written_skip_ok
// CHECK: whole_view_passed_skip_ok

// A `for` over an array iterates it in place (goose_spec.md §6.5): an
// element is read at its iteration, and a resizable or limited array's
// length before each iteration. Where the body writes the array, hiss reads
// each element at its iteration, over a variable or field path whose
// length the body leaves alone; any other such loop skips the function. A
// `for &x` loop writes its binder back at the end of each iteration, so its
// body may not name the array otherwise.
//
// A slice or reference local names other storage (goose_spec.md §2): where
// the function writes that and then reads the local, hiss reads the local
// out of it at each use, a slice as `(s.of xs)`, a reference as its
// referent; elsewhere it is the copy it was. What hiss cannot read there
// skips the function, the construct named.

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

    // A slice local read after its array is written: a view, read at use.
    let set_first = "fn set_first(s: i64[:]) -> i64 { s[0] = 50; return 7; } ";
    check_emit(
        "fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; let s = xs[0..2]; xs[0] = 50; return s[0]; }",
        "  let s := (← Hiss.view xs (0) (2))\n  xs := (← Hiss.set xs (0) (50))\n  return (← Hiss.get (s.of xs) 0)",
        "view_binding_ok",
    );
    check_emit(
        "fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; let s: i64[:] = xs; xs[1] = 50; return s[1]; }",
        "  let s := Hiss.View.whole xs\n",
        "view_whole_ok",
    );
    check_emit(
        "fn f() -> i64 { var xs: i64[4] = [1, 2, 3, 4]; let s = xs[1..]; let t = s[..^1]; xs[2] = 50; return t[1]; }",
        "  let t := (← Hiss.View.sub s xs (0) ((Hiss.len (s.of xs)) - (1)))\n",
        "view_sub_ok",
    );
    check_emit(
        "fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; var s = xs[0..2]; s = xs[1..3]; xs[1] = 50; return s[0]; }",
        "  let mut s := (← Hiss.view xs (0) (2))\n  s := (← Hiss.view xs (1) (3))\n",
        "view_rebound_ok",
    );
    // An element read before a call that writes the array is held first.
    src.clear(); src.append(set_first); src.append("fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; let s = xs[0..2]; return s[0] + set_first(xs); }");
    check_emit(src[..], "  let _h0 ← Hiss.get ((s.of xs)) (0)\n  let (_h2, _h1) ← set_first (xs)\n", "view_operand_held_ok");
    check_emit(
        "fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; let s = xs[..]; var t: i64 = 0; for x in s { xs[2] = 50; t += x; } return t; }",
        "  for _h0 in [0 : ((s.of xs)).size] do\n    let x := (← Hiss.get (s.of xs) (Int64.ofNat _h0))\n",
        "view_walked_ok",
    );
    // Not read after a write, nor after one in a branch that returns: the copy.
    check_emit(
        "fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; let s = xs[0..2]; let a = s[0]; xs[0] = 50; return a + xs[0]; }",
        "  let s := (← Hiss.slice xs 0 2)\n",
        "view_unread_copy_ok",
    );
    check_emit(
        "fn f(c: bool) -> i64 { var xs: i64[3] = [1, 2, 3]; let s = xs[0..2]; if c { let a = s[0]; xs[0] = 50; return a; } return s[0]; }",
        "  let s := (← Hiss.slice xs 0 2)\n",
        "view_exit_copy_ok",
    );
    // A reference is its referent; `&x` read as a value is `x`.
    check_emit(
        "fn f() -> i64 { var b: i64[>..] = [1, 2, 3]; let w = b; b.push(4); return w.len; }",
        "  b := b.push (4)\n  return Hiss.len (b)\n",
        "reference_ok",
    );
    check_emit(
        "fn f() -> i64 { var x: i64 = 7; let r = &x; return r + 1; }",
        "  let r := x\n",
        "addr_value_ok",
    );

    // What hiss cannot read at each use.
    check_skip(
        "fn f(c: bool) -> i64 { var xs: i64[3] = [1, 2, 3]; var ys: i64[3] = [4, 5, 6]; let s = if c { xs[..] } else { ys[..] }; xs[0] = 50; return s[0]; }",
        "-- hiss: skipped f:",
        "slice of an element or a value written while it is live: s (in f)",
        "value_view_skip_ok",
    );
    check_skip(
        "fn f(c: bool) -> i64 { var xs: i64[3] = [1, 2, 3]; var ys: i64[3] = [4, 5, 6]; let s = xs[..]; let t = if c { s } else { ys[..] }; xs[0] = 50; return t[0]; }",
        "-- hiss: skipped f:",
        "slice of an element or a value written while it is live: t (in f)",
        "branch_view_skip_ok",
    );
    check_skip(
        "fn f() -> i64 { var l: i64[..4] = [1, 2, 3]; let s = l[0..3]; l.pop(); l.push(9); return s[2]; }",
        "-- hiss: skipped f:",
        "slice of a limited array that shrinks while the slice is live: s (in f)",
        "limited_shrink_skip_ok",
    );
    check_skip(
        "fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; let s = xs[0..2]; xs[0] = 50; let a = s[0]; for s in 2 { } return a; }",
        "-- hiss: skipped f:",
        "slice variable declared again: s (in f)",
        "redeclared_skip_ok",
    );
    check_skip(
        "fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; var ys: i64[3] = [4, 5, 6]; var s = xs[0..2]; xs[0] = 50; let a = s[0]; s = ys[0..2]; return a + s[0]; }",
        "-- hiss: skipped f:",
        "slice variable bound to slices of two places: s (in f)",
        "two_places_skip_ok",
    );
    check_skip(
        "struct V { s: i64[:] } fn f(v: V&) -> i64 { var xs: i64[3] = [1, 2, 3]; let s = v.s[0..1]; v.s = xs[..]; v.s[0] = 9; return s[0]; }",
        "-- hiss: skipped f:",
        "slice of a slice assigned another while it is live: s (in f)",
        "repointed_skip_ok",
    );
    check_skip(
        "fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; let r = &xs[1]; xs[1] = 50; return r; }",
        "-- hiss: skipped f:",
        "reference to an element or a value written while it is live: r (in f)",
        "ref_element_skip_ok",
    );
    // A reference to a slice variable, which an assignment points elsewhere.
    check_skip(
        "fn f() -> i64 { var a: i64[>..] = [1, 2, 3]; var s = a[..]; let r = &s; s = a[1..2]; return r[0]; }",
        "-- hiss: skipped f:",
        "reference to an element or a value written while it is live: r (in f)",
        "ref_slice_var_skip_ok",
    );
    // A slice stored in a field: its array written, or written through it.
    check_skip(
        "struct V { s: i64[:] } fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; let v = V { s: xs[..] }; xs[0] = 50; return v.s[0]; }",
        "-- hiss: skipped f:",
        "slice stored in a field or an element, its array written while it is live: xs (in f)",
        "holder_written_skip_ok",
    );
    check_skip(
        "struct V { s: i64[:] } fn put(v: V&) { v.s[0] = 5; } fn f() -> i64 { var xs: i64[3] = [1, 2, 3]; var v = V { s: xs[..] }; put(v); return xs[0]; }",
        "-- hiss: skipped f:",
        "array read after a write through a slice stored in a field or an element: xs (in f)",
        "holder_through_skip_ok",
    );
    check_skip(
        "struct V { s: i64[:] } fn f(v: V) { v.s[0] = 1; }",
        "-- hiss: skipped f:",
        "write into a parameter that holds a slice: v (in f)",
        "value_param_skip_ok",
    );
    check_skip(
        "struct V { s: i64[:] } fn f(v: V&) { var w = v; w.s[0] = 1; }",
        "-- hiss: skipped f:",
        "write through a slice in a field: w.s (in f)",
        "field_copy_skip_ok",
    );
    // A whole array bound to a variable of a slice type is a slice of it: a
    // write through the variable, or giving it to be written, writes the
    // array, which hiss's copy would miss, and a view of it written back
    // would be no array.
    check_skip(
        "fn f() -> u8 { var buf: u8[3] = [1, 2, 3]; let s: u8[:] = buf; s[0] = 9; return buf[0]; }",
        "-- hiss: skipped f:",
        "write through reference binding s (in f)",
        "whole_view_written_skip_ok",
    );
    check_skip(
        "fn two(a: u8[:], b: u8[:]) { a[0] = 9; b[1] = a[0] + 1; } fn f() -> u8 { var buf: u8[5] = [1, 2, 3, 4, 5]; let s: u8[:] = buf; two(buf, s); return buf[1]; }",
        "-- hiss: skipped f:",
        "write through reference binding s (in f)",
        "whole_view_passed_skip_ok",
    );
}
