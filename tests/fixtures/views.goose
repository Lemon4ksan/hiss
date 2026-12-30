// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: walks 53 155 53 53 53 6 18 9 12 15 6

// A `for` over an array iterates it in place (goose_spec.md §6.5): each
// element is read at its iteration, so the body's writes to later elements
// are seen. Lean's `for x in xs do` iterates the `Array` it starts with;
// where the body writes the array, hiss reads each element at its
// iteration. Translated to lean/HissTests/Gen/Views.lean.

struct P { a: i64[3], n: i64 }

fn set_last(s: i64[:]) { s[2] = 50; }

// The body writes an element the loop has yet to read.
fn walk_fixed() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    var t:  i64    = 0;
    for x in xs {
        xs[2] = 50;
        t += x;
    }
    return t;
}

fn walk_indexed() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    var t:  i64    = 0;
    for x, i in xs {
        xs[2] = 50;
        t += x * (i + 1);
    }
    return t;
}

fn walk_call() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    var t:  i64    = 0;
    for x in xs {
        set_last(xs);
        t += x;
    }
    return t;
}

fn walk_growable() -> i64 {
    var b: i64[>..] = [1, 2, 3];
    var t: i64      = 0;
    for x in b {
        b[2] = 50;
        t += x;
    }
    return t;
}

fn walk_field() -> i64 {
    var p = P { a: [1, 2, 3], n: 0 };
    var t: i64 = 0;
    for x in p.a {
        p.a[2] = 50;
        t += x;
    }
    return t;
}

// Another field, which the loop does not walk.
fn walk_other_field() -> i64 {
    var p = P { a: [1, 2, 3], n: 0 };
    for x in p.a { p.n += x; }
    return p.n;
}

// The whole array assigned: its storage takes the new elements.
fn walk_assigned() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    var t:  i64    = 0;
    for x in xs {
        xs = [7, 8, 9];
        t += x;
    }
    return t;
}

// An inner `for &y` over the same array writes every element.
fn walk_nested() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    var t:  i64    = 0;
    for x in xs {
        for &y in xs { y += 1; }
        t += x;
    }
    return t;
}

// `for &x` writing only `x`, and reading the array's length.
fn ref_doubled() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    for &x in xs { x = x * 2; }
    return xs[0] + xs[1] + xs[2];
}

fn ref_len() -> i64 {
    var xs: i64[3] = [1, 2, 3];
    for &x in xs { x = x + xs.len; }
    return xs[0] + xs[1] + xs[2];
}

fn walk_unwritten() -> i64 {
    let xs: i64[3] = [1, 2, 3];
    var t: i64 = 0;
    for x in xs { t += x; }
    return t;
}

fn main() {
    print(
        "walks ", walk_fixed(), " ", walk_indexed(), " ", walk_call(), " ", walk_growable(), " ", walk_field(), " ",
        walk_other_field(), " ", walk_assigned(), " ", walk_nested(), " ", ref_doubled(), " ", ref_len(), " ",
        walk_unwritten(),
    );
}
