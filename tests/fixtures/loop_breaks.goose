// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: defers 106 5 101 15 5
// CHECK: write_back 11 21 103 203
// CHECK: never_falls 1003 3

// A `loop` that a `break` leaves reaches its end, and so does the block
// it ends (goose_spec.md §6.4): the defers declared in the block run after
// the loop, and a `for &x` body writes its element back. A `loop` that no
// `break` leaves (one inside it leaves only an inner loop) does not.
// Translated to lean/HissTests/Gen/LoopBreaks.lean.

// Defers of a branch, of a function's body and of an arm, after a loop.
fn in_branch(c: bool, log: i64&) {
    if c {
        defer { log += 100; }
        loop {
            log += 1;
            break;
        }
    }
    log += 5;
}

fn at_end(log: i64&) {
    defer { log += 100; }
    loop {
        log += 1;
        break;
    }
}

fn in_arm(k: i64, log: i64&) {
    match k {
        0 => {
            defer { log += 10; }
            loop {
                log += 5;
                break;
            }
        },
        _ => { log += 5; },
    }
}

// The element is written back after a loop ending a `for &x` body.
fn bump(xs: i64[:]) {
    for &x in xs {
        x = x * 10;
        loop {
            x += 1;
            break;
        }
    }
}

fn count_up(xs: i64[:]) {
    for &x in xs {
        var k: i64 = 0;
        loop {
            k += 1;
            if k == 3 { break; }
        }
        x = x * 100 + k;
    }
}

// The `break` here leaves the inner loop only: the outer one ends by its
// `return`, which runs the defer.
fn inner_break(n: i64, log: i64&) {
    defer { log += 1000; }
    var k: i64 = 0;
    loop {
        k += 1;
        while true { break; }
        if k >= n {
            log += k;
            return;
        }
    }
}

fn returns_inside(n: i64) -> i64 {
    var i: i64 = 0;
    loop {
        i += 1;
        if i > n { return i; }
    }
}

fn main() {
    var a: i64 = 0;
    var b: i64 = 0;
    var c: i64 = 0;
    var d: i64 = 0;
    var e: i64 = 0;
    in_branch(true, a);
    in_branch(false, b);
    at_end(c);
    in_arm(0, d);
    in_arm(1, e);
    print("defers ", a, " ", b, " ", c, " ", d, " ", e);
    var xs: i64[2] = [1, 2];
    bump(xs);
    var ys: i64[2] = [1, 2];
    count_up(ys);
    print("write_back ", xs[0], " ", xs[1], " ", ys[0], " ", ys[1]);
    var f: i64 = 0;
    inner_break(3, f);
    print("never_falls ", f, " ", returns_inside(2));
}
