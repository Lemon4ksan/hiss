// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: var_param_mut_ok
// CHECK: var_param_ref_once_ok
// CHECK: written_param_shadowed_ok
// CHECK: for_ref_slice_param_ok
// CHECK: for_ref_exit_writeback_ok
// CHECK: for_ref_idx_ok
// CHECK: for_ref_field_path_ok
// CHECK: for_ref_read_only_ok
// CHECK: owned_let_mut_ok
// CHECK: by_value_param_mut_ok
// CHECK: pop_field_expr_ok
// CHECK: ref_binding_push_skip_ok
// CHECK: ref_binding_var_skip_ok
// CHECK: ref_binding_addr_skip_ok
// CHECK: slice_copy_write_skip_ok
// CHECK: slice_view_mut_arg_skip_ok
// CHECK: for_ref_slice_expr_skip_ok
// CHECK: slice_rebind_ok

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

fn check_lacks(src: const u8[:], needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source("inline.goose", src, "", out, diags);
    if !clean || has_sub(out[..], needle) {
        print(label, " has: ", needle, "\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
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
    // A `var` parameter is a local copy, bound `let mut`.
    check_emit(
        "struct Big { a: i64, b: i64 } fn bump(var d: Big) -> Big { d.a += 1; return d; }",
        "def bump (d : Big) : Big := Id.run do\n  let mut d := d\n  d := { d with a := d.a + (1) }",
        "var_param_mut_ok",
    );
    // A mutable reference that is also written is rebound once.
    check_lacks(
        "fn f(out: u8[:]) { out[0] = 1; }",
        "  let mut out := out\n  let mut out := out",
        "var_param_ref_once_ok",
    );
    // A parameter the body declares again is not rebound: Lean refuses to shadow a `let mut`.
    check_emit(
        "fn f(x: i64) -> i64 { var x = x; x += 3; return x; }",
        "def f (x : Int64) : Int64 := Id.run do\n  let mut x := x\n  x := x + (3)\n  return x",
        "written_param_shadowed_ok",
    );
    // A `for &x` binder over a mutable slice parameter writes its element back.
    check_emit(
        "fn zero(out: u8[:]) { for &b in out { b = 0; } }",
        "  for _h0 in [0 : (out).size] do\n    let mut b := (out).getD _h0 default\n    b := 0\n    out := (out).set! _h0 b\n  return out",
        "for_ref_slice_param_ok",
    );
    // Before `break`, `continue` and `return` too.
    check_emit(
        "fn f(xs: i64[:]) -> i64 { for &x in xs { x = x + 1; if x > 3 { break; } if x == 2 { continue; } if x == 0 { return 7; } } return 0; }",
        "    if x > 3 then\n      xs := (xs).set! _h0 x\n      break\n    if x == 2 then\n      xs := (xs).set! _h0 x\n      continue\n    if x == 0 then\n      xs := (xs).set! _h0 x\n      return (7, xs)\n    xs := (xs).set! _h0 x\n",
        "for_ref_exit_writeback_ok",
    );
    check_emit(
        "fn add_index(xs: i64[:]) { for &x, i in xs { x = x + i; } }",
        "    let mut x := (xs).getD _h0 default\n    let i : Int64 := Int64.ofNat _h0\n    x := x + i\n    xs := (xs).set! _h0 x",
        "for_ref_idx_ok",
    );
    check_emit(
        "struct Bag { top: i64, items: i64[>..] } fn f(var b: Bag) -> Bag { for &x in b.items { x = x + 1; } return b; }",
        "    b := { b with items := (b.items).set! _h0 x }",
        "for_ref_field_path_ok",
    );
    // A binder only read: a plain loop, nothing written back to the `let`.
    check_emit(
        "fn f(n: i64) -> i64 { let e: i64[2] = [n, n]; var t: i64 = 0; for &v in e { t += v; } return t; }",
        "  let e : Array Int64 := #[n, n]\n  let mut t : Int64 := 0\n  for v in e do",
        "for_ref_read_only_ok",
    );
    // A copy passed to a mutable slice parameter is bound `let mut`.
    check_emit(
        "fn twice(s: i64[:]) { s[0] = s[0] * 2; } fn f() -> i64 { let xs: i64[2] = [1, 2]; twice(xs); return xs[1]; }",
        "  let mut xs : Array Int64 := #[1, 2]\n  let _h0 ← twice xs\n  xs := _h0",
        "owned_let_mut_ok",
    );
    check_emit(
        "fn twice(s: i64[:]) { s[0] = s[0] * 2; } fn f(ts: i64[2]) -> i64 { twice(ts); return ts[0]; }",
        "def f (ts : Array Int64) : Res Int64 := do\n  let mut ts := ts\n",
        "by_value_param_mut_ok",
    );
    // `pop` as a value, through a field path.
    check_emit(
        "struct Bag { top: i64, items: i64[>..] } fn f(var b: Bag) -> i64 { let v = b.items.pop(); return v; }",
        "  b := { b with items := (← Hiss.pop b.items) }",
        "pop_field_expr_ok",
    );
    // A binding that names another variable's storage (goose_spec.md §4.1) is a copy in
    // Lean: written through, it is skipped.
    check_skip(
        "fn f() -> i64 { var a: i64[>..] = []; let r = a; r.push(5); return a.len; }",
        "-- hiss: skipped f: unsupported write through reference binding r",
        "write through reference binding r (in f)",
        "ref_binding_push_skip_ok",
    );
    check_skip(
        "fn f(c: u8[>..]&) { var a = c; a.push(3); }",
        "-- hiss: skipped f: unsupported write through reference binding a",
        "write through reference binding a",
        "ref_binding_var_skip_ok",
    );
    check_skip(
        "struct P { x: i64 } fn f(ps: P[:]) { let r = &ps[0]; r = P { x: 1 }; }",
        "-- hiss: skipped f: unsupported write through reference binding r",
        "write through reference binding r",
        "ref_binding_addr_skip_ok",
    );
    check_skip(
        "fn f(src: u8[:]) { let v = src; v[0] = 1; }",
        "-- hiss: skipped f: unsupported write through reference binding v",
        "write through reference binding v",
        "slice_copy_write_skip_ok",
    );
    check_skip(
        "fn twice(s: i64[:]) { s[0] = s[0] * 2; } fn f(xs: i64[:]) { let v = xs[1..]; twice(v); }",
        "-- hiss: skipped f: unsupported write through reference binding v",
        "write through reference binding v",
        "slice_view_mut_arg_skip_ok",
    );
    check_skip(
        "fn f(xs: i64[:]) { for &x in xs[1..] { x = 0; } }",
        "-- hiss: skipped f: unsupported write through for &x binder over a value that is not a variable: x",
        "write through for &x binder over a value that is not a variable: x",
        "for_ref_slice_expr_skip_ok",
    );
    // Another slice assigned to a slice variable writes nothing through it.
    check_emit(
        "fn f(src: const u8[:]) -> i64 { var s = src; while s.len > 1 { s = s[1..]; } return s.len; }",
        "    s := (← Hiss.slice s 1 (Hiss.len s))",
        "slice_rebind_ok",
    );
}
