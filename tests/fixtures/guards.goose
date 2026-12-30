// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: loops 6 1245 12 20204 7
// CHECK: branches 6 -1 4 -1 5 30 10 20 30 5 9 7 9
// CHECK: elses 103 5 42 100 5
// CHECK: blocks 321 1 6 1 11 20 31 0 300 400 33 30
// CHECK: conditions 2 2

// A guard guards the rest of the block it is in, whatever kind of block
// that is (goose_spec.md §6.4): `guard c; rest` is `if c { rest }`, and
// `guard c else { s } rest` is `if c { rest } else { s }`. An else that
// reaches its end runs instead of the rest of the block, which then ends;
// one that leaves (`return`, `break`, `continue`, `abort()`) leaves the
// rest after it. Translated to lean/HissTests/Gen/Guards.lean.

// In a loop's body the rest of the iteration is skipped.
fn evens(n: i64) -> i64 {
    var s: i64 = 0;
    for i in n {
        guard i % 2 == 0;
        s += i;
    }
    return s;
}

fn skip_three(n: i64) -> i64 {
    var j: i64 = 0;
    var s: i64 = 0;
    while j < n {
        j++;
        guard j != 3;
        s = s * 10 + j;
    }
    return s;
}

// An else that leaves: the rest of the block follows the guard.
fn until_three() -> i64 {
    var k: i64 = 0;
    var s: i64 = 0;
    loop {
        k++;
        guard k < 3 else { break; }
        s = s * 10 + k;
    }
    return s;
}

// A guard in the rest of another.
fn nested(n: i64) -> i64 {
    var s: i64 = 0;
    for i in n {
        guard i % 2 == 0;
        s += 1;
        guard i % 3 == 0 else { s += 100; }
        s += 10000;
    }
    return s;
}

// The rest of the iteration may leave it too.
fn rest_jumps(n: i64) -> i64 {
    var s: i64 = 0;
    for i in n {
        guard i > 0;
        if i == 3 { continue; }
        if i == 5 { break; }
        s += i;
    }
    return s;
}

// Directly in a function's body: an else that reaches its end ends the
// function, an else with a value gives the function's result.
fn fallback(n: i64, r: i64&) {
    guard n > 0 else { r = -1; }
    r = n * 2;
}

fn half(n: i64) -> i64 {
    guard n % 2 == 0 else { -1 }
    n / 2
}

fn classify(n: i64) -> i64 {
    guard n >= 0 else {
        let m = 0 - n;
        m * 10
    }
    let k = n + 1;
    k
}

// In a branch of an `if`, and in an arm of a `match`.
fn branch(c: bool, d: bool) -> i64 {
    var s: i64 = 1;
    if c {
        guard d;
        s = 2;
    } else {
        s = 3;
    }
    return s * 10;
}

fn arm(k: i64, d: bool) -> i64 {
    var s: i64 = 0;
    match k {
        0 => {
            guard d;
            s = 5;
        },
        _ => {
            guard !d else { s = 7; }
            s = 9;
        },
    }
    return s;
}

// Elses that reach their end on some path: through an `if` that leaves on
// one branch only, after a loop whose `break` leaves only that loop.
fn partial_leave(n: i64) -> i64 {
    var s: i64 = 0;
    for i in n {
        guard i != 2 else {
            if n > 5 { continue; }
            s += 100;
        }
        s += 1;
    }
    return s;
}

fn inner_break(n: i64) -> i64 {
    var s: i64 = 0;
    for i in n {
        guard i % 2 == 1 else {
            for j in 10 {
                if j == 2 { break; }
                s += 10;
            }
        }
        s += 1;
    }
    return s;
}

// A guard that ends its block, and one whose else aborts.
fn last_guard(n: i64) -> i64 {
    var s: i64 = 0;
    for i in n {
        s += i;
        guard s < 5 else { s = 100; }
    }
    return s;
}

fn checked(n: i64) -> i64 {
    guard n >= 0 else { abort("negative"); }
    return n + 1;
}

// The defers declared after a guard are in the block it skips: they run
// where it holds, after the rest, before the defers declared before it.
fn deferred(c: bool, log: i64&) {
    defer { log = log * 10 + 1; }
    guard c;
    defer { log = log * 10 + 2; }
    log = log * 10 + 3;
}

fn defer_guard(c: bool, log: i64&) {
    defer {
        guard c;
        log = log + 5;
    }
    log = log + 1;
}

// In a `for &x` loop the element is written back on both paths.
fn bump_odd(xs: i64[:]) {
    for &x in xs {
        x = x * 10;
        guard x % 20 != 0;
        x = x + 1;
    }
}

fn mark(xs: i64[:]) {
    for &x in xs {
        x = x + 1;
        guard x > 2 else { x = 0; }
        x = x * 100;
    }
}

// In a block of its own.
fn scoped(c: bool) -> i64 {
    var s: i64 = 0;
    for i in 3 {
        s += 10;
        {
            guard c;
            s += i;
        }
    }
    return s;
}

// Conditions that may abort, and that short-circuit.
fn ratio(xs: const u8[:], d: i64) -> i64 {
    var n: i64 = 0;
    for i in xs.len {
        guard xs[i] / d > 1;
        n += 1;
    }
    return n;
}

fn short(xs: const u8[:]) -> i64 {
    var n: i64 = 0;
    for i in 4 {
        guard i < xs.len && xs[i] > 3;
        n += 1;
    }
    return n;
}

fn main() {
    print("loops ", evens(5), " ", skip_three(5), " ", until_three(), " ", nested(7), " ", rest_jumps(10));
    var r1: i64 = 0;
    var r2: i64 = 0;
    fallback(3, r1);
    fallback(-3, r2);
    print("branches ", r1, " ", r2, " ", half(8), " ", half(7), " ", classify(4), " ", classify(-3), " ",
        branch(true, false), " ", branch(true, true), " ", branch(false, true), " ",
        arm(0, true), " ", arm(1, false), " ", arm(1, true), " ", arm(2, false));
    print("elses ", partial_leave(4), " ", partial_leave(6), " ", inner_break(4), " ", last_guard(4), " ", checked(4));
    var l1: i64 = 0;
    var l2: i64 = 0;
    var l3: i64 = 0;
    var l4: i64 = 0;
    deferred(true, l1);
    deferred(false, l2);
    defer_guard(true, l3);
    defer_guard(false, l4);
    var xs: i64[3] = [1, 2, 3];
    bump_odd(xs);
    var ys: i64[3] = [1, 2, 3];
    mark(ys);
    print("blocks ", l1, " ", l2, " ", l3, " ", l4, " ", xs[0], " ", xs[1], " ", xs[2], " ",
        ys[0], " ", ys[1], " ", ys[2], " ", scoped(true), " ", scoped(false));
    let bs: u8[3] = [1, 5, 9];
    print("conditions ", ratio(bs, 2), " ", short(bs));
}
