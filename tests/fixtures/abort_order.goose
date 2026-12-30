// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: assigned 50 60 9 106 50 50 50 30 7 50
// CHECK: operands 5 5 5 2

// Goose resolves an assignment's destination before its right-hand side
// runs (goose_spec.md §2), so an element assignment checks its index
// first: with the index out of bounds and the right-hand side aborting
// too, Goose reports the index. hiss checks it first where that side may
// abort (Hiss.checkIndex). Operands, arguments and slices abort left to
// right, as hiss already wrote them. Translated to
// lean/HissTests/Gen/AbortOrder.lean.

struct P { a: i64[3], n: i64 }

fn div0(a: i64, b: i64) -> i64 { return a / b; }

fn chk(b: bool) -> i64 {
    assert(b);
    return 9;
}

fn bumpz(x: i64&, z: i64) -> i64 {
    x = x + 1;
    return 600 / z + x;
}

// An element assignment's index against its right-hand side.
fn set_call(i: i64, z: i64) -> i64 {
    var xs: i64[3] = [1, 2, 3];
    xs[i] = div0(50, z);
    return xs[i];
}

fn set_op(i: i64, z: i64) -> i64 {
    var xs: i64[3] = [1, 2, 3];
    xs[i] = 60 / z;
    return xs[i];
}

fn set_assert(i: i64, ok: bool) -> i64 {
    var xs: i64[3] = [1, 2, 3];
    xs[i] = chk(ok);
    return xs[i];
}

fn set_writer(i: i64, z: i64) -> i64 {
    var xs: i64[3] = [1, 2, 3];
    var k:  i64    = 5;
    xs[i] = bumpz(k, z);
    return xs[i];
}

fn set_field(i: i64, z: i64) -> i64 {
    var p = P { a: [1, 2, 3], n: 0 };
    p.a[i] = div0(50, z);
    return p.a[i];
}

fn set_growable(i: i64, z: i64) -> i64 {
    var b: i64[>..] = [1, 2, 3];
    b[i] = div0(50, z);
    return b[i];
}

fn set_slice(s: i64[:], i: i64, z: i64) -> i64 {
    s[i] = div0(50, z);
    return s[i];
}

fn set_if(i: i64, z: i64) -> i64 {
    var xs: i64[3] = [1, 2, 3];
    xs[i] = if z == 0 { div0(1, z) } else { 30 / z };
    return xs[i];
}

// Against another index: both fail out of bounds, which either order
// gives, so hiss writes no check.
fn set_index(i: i64, j: i64) -> i64 {
    var xs: i64[3] = [1, 2, 3];
    let ys: i64[3] = [5, 6, 7];
    xs[i] = ys[j];
    return xs[i];
}

// An index read out of another array: its own check, then the element's,
// then the right-hand side.
fn set_inner(i: i64, j: i64, z: i64) -> i64 {
    var xs: i64[3] = [1, 2, 3];
    let ys: i64[3] = [0, 1, 7];
    xs[ys[i]] = div0(50 * j, z);
    return xs[ys[i]];
}

// Operands abort left to right: index against division, a call against
// an index, a slice against a division.
fn get_div(i: i64, z: i64) -> i64 {
    let xs: i64[3] = [1, 2, 3];
    return xs[i] + 6 / z;
}

fn div_get(i: i64, z: i64) -> i64 {
    let xs: i64[3] = [1, 2, 3];
    return 6 / z + xs[i];
}

fn call_get(i: i64, z: i64) -> i64 {
    let xs: i64[3] = [1, 2, 3];
    return div0(6, z) + xs[i];
}

fn slice_div(n: i64, z: i64) -> i64 {
    let xs: i64[3] = [1, 2, 3];
    let s = xs[0..n];
    return s.len + div0(1, z);
}

fn main() {
    var arr: i64[3] = [1, 2, 3];
    print(
        "assigned ", set_call(1, 1), " ", set_op(1, 1), " ", set_assert(1, true), " ", set_writer(1, 6), " ",
        set_field(1, 1), " ", set_growable(1, 1), " ", set_slice(arr, 1, 1), " ", set_if(1, 1), " ",
        set_index(1, 2), " ", set_inner(1, 1, 1),
    );
    print("operands ", get_div(1, 2), " ", div_get(1, 2), " ", call_get(1, 2), " ", slice_div(1, 1));
}
