// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: ranges 45 10 6 750 39
// CHECK: recursions 1 -1 2 25 140 203 5 4 15 2196 4 65000
// CHECK: captured 1 2 56098 14100 205 499
// CHECK: left 51005 7 3 2
// CHECK: functions 120 6 6 5 10 3 15 10 8 2 55 12
// CHECK: edges -1 2 5 1 7 0 0 0 0

// Counted `while` loops and decreasing recursion (goose_spec.md §6.4,
// §7.8), written so that Lean proves them terminating. A loop whose
// counter steps once toward a fixed bound on every path round it runs at
// most `Hiss.trips` times: exactly a counted range, a `for` over its
// trips; otherwise a `let rec` with `termination_by` its trips. A
// recursive function whose argument goes down by one under a guard, or is
// replaced by a remainder by it, is a `def` with `termination_by` it.
// The other loops and recursions are written as before. Translated to
// lean/HissTests/Gen/TerminatingLoops.lean.

struct Acc { n: i64, total: i64 }

// Counted ranges: a `for` over the trips.
fn sum_to(n: i64) -> i64 {
    var i: i64 = 0;
    var s: i64 = 0;
    while i < n {
        s += i;
        i += 1;
    }
    return s;
}

fn count_down(n: u32) -> u32 {
    var k = n;
    var c: u32 = 0;
    while k > 0 {
        k -= 1;
        c += 2;
    }
    return c;
}

// An inclusive bound, counting down to it.
fn down_to_zero(n: i32) -> i32 {
    var k = n;
    var t: i32 = 0;
    while k >= 0 {
        t += k;
        k--;
    }
    return t;
}

// An inclusive bound, counting up to it; the counter's step first.
fn up_to(n: u8) -> u32 {
    var i = n;
    var t: u32 = 0;
    while i <= 250 {
        i = i + 1;
        t += i;
    }
    return t;
}

// The bound a field of a value the loop leaves alone.
fn field_bound(a: Acc) -> i64 {
    var i: i64 = 0;
    var t: i64 = 0;
    while i < a.n {
        t += a.total + i;
        i++;
    }
    return t;
}

// Recursions: a `return`, a condition with more after the comparison,
// a `break`, a `continue`, nested loops, a reference parameter and a
// field in the state, the counter compared on the right.
fn index_of(xs: const u8[:], b: u8) -> i64 {
    var i: i64 = 0;
    while i < xs.len {
        if xs[i] == b { return i; }
        i += 1;
    }
    return -1;
}

fn run_len(xs: const u8[:], b: u8) -> i64 {
    var i: i64 = 0;
    while i < xs.len && xs[i] == b { i += 1; }
    return i;
}

fn odd_sum(n: i64) -> i64 {
    var i: i64 = 0;
    var t: i64 = 0;
    while i < n {
        i += 1;
        if i % 2 == 0 { continue; }
        t += i;
    }
    return t;
}

fn squares_to(n: i64) -> i64 {
    var i: i64 = 0;
    var t: i64 = 0;
    while i < n {
        if t > 100 { break; }
        t += i * i;
        i += 1;
    }
    return t;
}

fn pair_sum(xs: const i64[:], k: i64) -> i64 {
    var i: i64 = 0;
    while i < xs.len {
        var j: i64 = i;
        while j < xs.len {
            if xs[i] + xs[j] == k { return i * 100 + j; }
            j += 1;
        }
        i += 1;
    }
    return -1;
}

fn first_big(xs: const i64[:], lim: i64) -> i64 {
    var i: i64 = 0;
    while i < 3 {
        for x in xs {
            if x > lim + i { return x; }
        }
        i += 1;
    }
    return 0;
}

fn fill(out: u8[>..]&, n: i64) {
    var i: i64 = 0;
    while i < n {
        if out.len > 6 { break; }
        out.push(65 + i as! u8);
        i += 1;
    }
}

fn fill_len(n: i64) -> i64 {
    var out: u8[>..] = [];
    fill(out, n);
    return out.len;
}

fn acc(n: i64) -> i64 {
    var a = Acc { n: 0, total: 0 };
    if n > 0 {
        var k = n;
        while 0 < k {
            a.total += k;
            k -= 1;
            if a.total > 1000 { break; }
        }
    }
    return a.total;
}

fn capped(n: u8) -> u32 {
    var i = n;
    var t: u32 = 0;
    while i <= 250 {
        t += i;
        if t > 2000 { break; }
        i += 1;
    }
    return t;
}

fn right(n: i16) -> i16 {
    var i = n;
    var t: i16 = 0;
    while -3 < i {
        i -= 1;
        if i == 2 { continue; }
        t += 1;
    }
    return t + i;
}

// A range and a recursion in one function.
fn two(n: i64) -> i64 {
    var s: i64 = 0;
    var i: i64 = 0;
    while i < n { s += i; i += 1; }
    var j: i64 = 10;
    while j > 0 && s < 100 { s += j; j -= 1; }
    return s * 1000 + j;
}

// A variable written before the loop and read in it, a named constant as
// the bound, a `return` from a function with no result, with a reference
// parameter.
fn first_over(xs: const i64[:], n: i64) -> i64 {
    var lim: i64 = 10;
    if n > 5 { lim = 20; }
    var i: i64 = 0;
    while i < xs.len {
        if xs[i] > lim { return i; }
        i += 1;
    }
    return -1;
}

const LIMIT: i64 = 100;

fn to_limit(start: i64) -> i64 {
    var i = start;
    var t: i64 = 0;
    while i < LIMIT {
        if t > 50 { break; }
        t += 7;
        i += 1;
    }
    return t * 1000 + i;
}

fn stop_at(xs: const i64[:], k: i64) {
    var i: i64 = 0;
    while i < xs.len {
        if xs[i] == k { return; }
        i += 1;
    }
}

fn fill_until(out: i64[>..]&, xs: const i64[:], k: i64) {
    var i: i64 = 0;
    while i < xs.len {
        if xs[i] == k { return; }
        out.push(xs[i]);
        i += 1;
    }
    out.push(-1);
}

fn fill_count(k: i64) -> i64 {
    var out: i64[>..] = [];
    fill_until(out, [4, 5, 6, 7], k);
    return out.len * 100 + out[out.len - 1];
}

// Left as they were: a step of two, a counter stepped twice on a path, a
// bound the loop writes, a `!=` condition, a bound that calls; a step in a
// branch Lean's `do` joins after its `if`, which a recursion's termination
// proof would not see.
fn left_as_is(n: i64) -> i64 {
    var i: i64 = 0;
    var t: i64 = 0;
    while i < n { t += 1; i += 2; }
    var j: i64 = 0;
    while j < n { j += 1; if t > 3 { j += 1; } }
    var m = n;
    var k: i64 = 0;
    while k < m { k += 1; m -= 1; }
    return t * 10000 + j * 100 + k;
}

fn gcd_loop(a: u32, b: u32) -> u32 {
    var x = a;
    var y = b;
    while y != 0 {
        let t = x % y;
        x = y;
        y = t;
    }
    return x;
}

fn sign_bytes(v: i64) -> i64 {
    var n: i64 = 8;
    while n > 1 {
        let top = (v >> (8 * (n - 1))) & 0xff;
        if top == 0 { n--; } else { break; }
    }
    return n;
}

fn half(n: i64) -> i64 { return n / 2; }

fn call_bound(n: i64) -> i64 {
    var i: i64 = 0;
    while i < half(n) { i += 1; }
    return i;
}

// Recursive functions: an argument counted down to zero or above a
// bound, counted up below one, replaced by a remainder by it; none at all.
recursive fn fact(n: u64) -> u64 {
    if n == 0 { return 1; }
    return n * fact(n - 1);
}

recursive fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { return a; }
    return gcd(b, a % b);
}

recursive fn gcd_signed(a: i32, b: i32) -> i32 {
    if b != 0 { return gcd_signed(b, a % b); }
    return a;
}

recursive fn depth(n: i64) -> i64 {
    if n == 0 { return 0; }
    return depth(n - 1) + 1;
}

recursive fn tri(n: i64) -> i64 {
    if n <= 0 { return 0; }
    return n + tri(n - 1);
}

recursive fn both_pos(n: i64, m: i64) -> i64 {
    if n > 0 && m > 0 { return both_pos(n - 1, m) + 1; }
    return n;
}

recursive fn guarded(n: u16) -> u16 {
    guard n != 0 else { return 7; }
    return guarded(n - 1) + 2;
}

recursive fn in_range(n: i32) -> i32 {
    if n < 1 || n > 1000 { return 0; }
    return n + in_range(n - 1);
}

recursive fn doubling(n: i64) -> i64 {
    if n >= 5 {
        return 1;
    } else {
        return doubling(n + 1) * 2;
    }
}

// The guard before a join of two branches.
recursive fn joined(n: i64) -> i64 {
    var t: i64 = 0;
    if n <= 0 { return 0; }
    if n > 5 { t = 1; } else { t = 2; }
    return t + joined(n - 1);
}

recursive fn not_recursive(n: i64) -> i64 {
    return n + 1;
}

// Left as it was: two calls back, one by two.
recursive fn fib(n: i64) -> i64 {
    if n < 2 { return n; }
    return fib(n - 1) + fib(n - 2);
}

fn main() {
    print("ranges ", sum_to(10), " ", count_down(5), " ", down_to_zero(3), " ", up_to(248), " ",
        field_bound(Acc { n: 3, total: 12 }));
    print("recursions ", index_of("goose", 'o'), " ", index_of("goose", 'x'), " ", run_len([7, 7, 3], 7), " ", odd_sum(10),
        " ", squares_to(10), " ", pair_sum([1, 2, 3, 4], 7), " ", first_big([1, 5, 9], 4), " ", fill_len(4), " ",
        acc(5), " ", capped(240), " ", right(5), " ", two(5));
    stop_at([1, 2], 2);
    print("captured ", first_over([5, 15, 25], 3), " ", first_over([5, 15, 25], 9), " ", to_limit(90), " ", to_limit(98),
        " ", fill_count(6), " ", fill_count(9));
    print("left ", left_as_is(9), " ", gcd_loop(21, 14), " ", call_bound(7), " ", sign_bytes(300));
    print("functions ", fact(5), " ", gcd(12, 18), " ", gcd_signed(-12, 18), " ", depth(5), " ", tri(4), " ",
        both_pos(3, 1), " ", guarded(4), " ", in_range(4), " ", doubling(2), " ", not_recursive(1), " ", fib(10), " ",
        joined(7));
    print("edges ", index_of("", 1), " ", run_len([7, 7], 7), " ", gcd(5, 0), " ", gcd_signed(7, -2), " ", fill_len(9),
        " ", capped(251), " ", sum_to(-3), " ", count_down(0), " ", down_to_zero(-1));
}
