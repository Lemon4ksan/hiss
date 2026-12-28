// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: var_params 2 10 2
// CHECK: zero 0
// CHECK: bump_until 3 20 3 8 4 9
// CHECK: add_index 10 21 32
// CHECK: first_big 6 2 6 5
// CHECK: bump_items 101 102 1
// CHECK: copies 12 8 12 3

// Writes Lean holds immutable unless hiss binds them `let mut`: `var`
// parameters, `for &x` binders written back to what the loop iterates, and
// copies passed to mutable slice parameters; translated to
// lean/HissTests/Gen/Writes.lean.

struct Big { a: i64, b: i64 }
struct Bag { top: i64, items: i64[>..] }

fn bump(var d: Big) -> Big {
    d.a += 1;
    return d;
}

fn var_scalar(var x: i64) -> i64 {
    x = x + 1;
    return x * 2;
}

fn trim_spaces(var s: const u8[:]) -> i64 {
    while s.len > 0 && s[0] == ' ' { s = s[1..]; }
    return s.len;
}

fn zero(out: u8[:]) {
    for &b in out { b = 0; }
}

// Each exit from an iteration writes the element back first.
fn bump_until(xs: i64[:], limit: i64) -> i64 {
    var n: i64 = 0;
    for &x in xs {
        x = x + 1;
        n += 1;
        if x > limit { break; }
        if x == 3 { continue; }
        x = x * 10;
    }
    return n;
}

fn add_index(xs: i64[:]) {
    for &x, i in xs { x = x + i; }
}

fn first_big(xs: i64[:]) -> i64 {
    for &x in xs {
        x = x * 2;
        if x > 5 { return x; }
    }
    return -1;
}

fn bump_items(var b: Bag) -> Bag {
    for &x in b.items { x = x + 100; }
    return b;
}

fn twice(s: i64[:]) {
    for &x in s { x = x * 2; }
}

fn owned_let() -> i64 {
    let xs: i64[3] = [1, 2, 3];
    twice(xs);
    return xs[0] + xs[1] + xs[2];
}

fn by_value(ts: i64[3]) -> i64 {
    twice(ts);
    return ts[0];
}

// Not written through: a plain loop over the `let`.
fn read_only(n: i64) -> i64 {
    let e: i64[3] = [n, n + 1, n + 2];
    var t: i64 = 0;
    for &v in e { t += v; }
    return t;
}

fn pop_top(var b: Bag) -> i64 {
    let v = b.items.pop();
    return v + b.items.len;
}

fn main() {
    print("var_params ", bump(Big { a: 1, b: 2 }).a, " ", var_scalar(4), " ", trim_spaces("  ab"));
    var buf: u8[4] = [1, 2, 3, 4];
    zero(buf);
    print("zero ", buf[0] + buf[3]);
    var xs: i64[5] = [1, 2, 7, 4, 9];
    let n = bump_until(xs, 6);
    print("bump_until ", n, " ", xs[0], " ", xs[1], " ", xs[2], " ", xs[3], " ", xs[4]);
    var ys: i64[3] = [10, 20, 30];
    add_index(ys);
    print("add_index ", ys[0], " ", ys[1], " ", ys[2]);
    var zs: i64[3] = [1, 3, 5];
    let fb = first_big(zs);
    print("first_big ", fb, " ", zs[0], " ", zs[1], " ", zs[2]);
    var items: i64[>..] = [];
    items.push(1);
    items.push(2);
    let b = bump_items(Bag { top: 0, items: copy(items) });
    print("bump_items ", b.items[0], " ", b.items[1], " ", items[0]);
    print("copies ", owned_let(), " ", by_value([4, 5, 6]), " ", read_only(3), " ", pop_top(Bag { top: 0, items: copy(items) }));
}
