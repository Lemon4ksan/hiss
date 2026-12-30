// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: parity true true false
// CHECK: cycles 8 27 0
// CHECK: order 63 133
// CHECK: refs 32 12

// Call cycles of several functions (goose_spec.md §7.8): each is one
// `mutual` block of `partial def`s, so that each function may call those
// written after it. Translated to lean/HissTests/Gen/MutualRecursion.lean.

// Two functions, the entry marked `recursive`.
recursive fn is_even(n: u32) -> bool {
    if n == 0 { return true; }
    return is_odd(n - 1);
}

fn is_odd(n: u32) -> bool {
    if n == 0 { return false; }
    return is_even(n - 1);
}

// A cycle that may abort: each of its functions is in `Res`.
recursive fn collatz_up(n: i64, steps: i64) -> i64 {
    if n <= 1 { return steps; }
    if n % 2 == 0 { return collatz_down(n, steps); }
    return collatz_up(3 * n + 1, steps + 1);
}

fn collatz_down(n: i64, steps: i64) -> i64 {
    return collatz_up(n / 2, steps + 1);
}

// A function the cycle reaches only through another: `c` calls `b`, and
// `r` calls `c`. One cycle of four.
recursive fn r(n: i64) -> i64 {
    if n <= 0 { return 0; }
    return a(n - 1) + c(n - 1);
}

fn a(n: i64) -> i64 { return b(n); }

fn b(n: i64) -> i64 {
    if n <= 0 { return 1; }
    return r(n - 1);
}

fn c(n: i64) -> i64 { return b(n) * 2; }

// A function a cycle calls comes before it, and one calling it after it;
// a reference parameter is written back through the cycle; a second cycle
// calls the first.
fn leaf(n: i64) -> i64 { return n * 10; }

recursive fn down(n: i64, acc: i64&) {
    if n <= 0 { return; }
    acc += leaf(n);
    across(n - 1, acc);
}

fn across(n: i64, acc: i64&) {
    acc += 1;
    down(n, acc);
}

fn total(n: i64) -> i64 {
    var acc: i64 = 0;
    down(n, acc);
    return acc;
}

recursive fn ping(n: i64) -> i64 {
    if n <= 0 { return total(2); }
    return pong(n - 1) + 1;
}

fn pong(n: i64) -> i64 {
    if is_even(n as u32) { return ping(n) * 2; }
    return ping(n);
}

fn main() {
    print("parity ", is_even(10), " ", is_odd(7), " ", is_even(7));
    print("cycles ", collatz_up(6, 0), " ", r(5), " ", r(0));
    print("order ", total(3), " ", ping(3));
    var x: i64 = 0;
    var y: i64 = 0;
    down(2, x);
    across(1, y);
    print("refs ", x, " ", y);
}
