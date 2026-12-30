// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: index_checked_first_ok
// CHECK: index_checked_before_call_ok
// CHECK: field_index_checked_first_ok
// CHECK: inner_index_held_ok
// CHECK: slice_param_index_checked_ok
// CHECK: bounds_only_rhs_unchecked_ok
// CHECK: pure_rhs_unchecked_ok

// Goose resolves an assignment's destination before its right-hand side
// runs (goose_spec.md §2): an element assignment checks its index first,
// and `Hiss.set` checks it after the right-hand side. Where that side may
// abort otherwise than out of bounds, hiss checks the index first
// (`Hiss.checkIndex`); where it may only fail out of bounds, as the index
// does, either order gives `.outOfBounds`, and there is no check.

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

fn main() {
    let div0 = "fn div0(a: i64, b: i64) -> i64 { return a / b; } ";
    let bumpz = "fn bumpz(x: i64&, z: i64) -> i64 { x = x + 1; return x / z; } ";
    var src: u8[>..] = [];

    // A right-hand side that may divide by zero: the index is checked first.
    src.clear(); src.append(div0); src.append("fn f(i: i64, z: i64) -> i64 { var xs: i64[3] = [1, 2, 3]; xs[i] = div0(5, z); return xs[0]; }");
    check_emit(src[..], "  Hiss.checkIndex xs (i)\n  xs := (← Hiss.set xs (i) ((← div0 5 z)))", "index_checked_first_ok");
    // Before a call that writes a variable, which hiss writes as statements.
    src.clear(); src.append(bumpz); src.append("fn f(i: i64, z: i64) -> i64 { var xs: i64[3] = [1, 2, 3]; var k: i64 = 0; xs[i] = bumpz(k, z); return xs[0]; }");
    check_emit(src[..], "  Hiss.checkIndex xs (i)\n  let (_h1, _h0) ← bumpz (k) (z)\n  k := _h0\n  xs := (← Hiss.set xs (i) (_h1))", "index_checked_before_call_ok");
    // An element of a field.
    src.clear(); src.append(div0); src.append("struct P { a: i64[3], n: i64 } fn f(i: i64, z: i64) -> i64 { var p = P { a: [1, 2, 3], n: 0 }; p.a[i] = div0(5, z); return p.a[0]; }");
    check_emit(src[..], "  Hiss.checkIndex p.a (i)\n  let _h0 ← Hiss.set p.a (i) ((← div0 5 z))", "field_index_checked_first_ok");
    // An index read out of another array is read once, before the check.
    src.clear(); src.append(div0); src.append("fn f(i: i64, z: i64) -> i64 { var xs: i64[3] = [1, 2, 3]; let ys: i64[3] = [0, 1, 2]; xs[ys[i]] = div0(5, z); return xs[0]; }");
    check_emit(src[..], "  let _h0 := (← Hiss.get ys i)\n  Hiss.checkIndex xs (_h0)\n  xs := (← Hiss.set xs (_h0) ((← div0 5 z)))", "inner_index_held_ok");
    // An element of a slice parameter.
    check_emit(
        "fn f(s: i64[:], i: i64, z: i64) -> i64 { s[i] = 5 / z; return s[0]; }",
        "  Hiss.checkIndex s (i)\n  s := (← Hiss.set s (i) ((← Hiss.div 5 z)))",
        "slice_param_index_checked_ok",
    );
    // A right-hand side that may only fail out of bounds, or not at all.
    check_lacks(
        "fn f(i: i64, j: i64) -> i64 { var xs: i64[3] = [1, 2, 3]; let ys: i64[3] = [4, 5, 6]; xs[i] = ys[j]; return xs[0]; }",
        "Hiss.checkIndex",
        "bounds_only_rhs_unchecked_ok",
    );
    check_lacks(
        "fn f(i: i64, z: i64) -> i64 { var xs: i64[3] = [1, 2, 3]; xs[i] = z * 2; return xs[0]; }",
        "Hiss.checkIndex",
        "pure_rhs_unchecked_ok",
    );
}
