// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: emod 2
// CHECK: tdiv -2
// CHECK: gcd 6
// CHECK: divmod 2 1
// CHECK: add -2147483648
// CHECK: abs_diff 7
// CHECK: clamp1 100
// CHECK: clamp2 20
// CHECK: widen -1
// CHECK: trunc 44
// CHECK: mix 3923430328
// CHECK: widen_ref 8589934590 12
// CHECK: vols 4008
// CHECK: low_mask 7

// Phase 0 scalar fixture translated to lean/HissTests/Gen/Basic.lean.
import std;

fn add(a: i32, b: i32) -> i32 {
    return a + b;
}

fn abs_diff(a: i32, b: i32) -> i32 {
    if a > b {
        return a - b;
    }
    return b - a;
}

fn emod(a: i32, b: i32) -> i32 {
    return a % b;
}

fn tdiv(a: i64, b: i64) -> i64 {
    return a / b;
}

fn clamp(x: u8, lo: u8, hi: u8) -> u8 {
    guard lo <= hi else { return lo; }
    if x < lo {
        return lo;
    }
    if x > hi {
        return hi;
    }
    return x;
}

fn gcd(a: u32, b: u32) -> u32 {
    var x = a;
    var y = b;
    while y != 0 {
        let t = x % y;
        x = y;
        y = t;
    }
    return x;
}

fn divmod(a: i32, b: i32) -> i32, i32 {
    return a / b, a % b;
}

fn widen(x: i32) -> i64 {
    return x as i64;
}

fn trunc(x: i64) -> u8 {
    return x as! u8;
}

fn mix(a: u32, b: u32) -> u32 {
    return (a ^ b) << 3 | (a >> 29);
}

// A u32 result widened where it is bound (let, var, assignment), from a
// call that takes a mutable ref.
fn get4(c: i64&) -> u32 {
    c += 4;
    return 0xffffffff;
}

fn widen_ref(c: i64&) -> u64 {
    let x: u64 = get4(c);
    var y: u64 = get4(c);
    y = get4(c);
    return x + y;
}

// Overloads of one arity, told apart by their parameter types.
struct Sq { s: i64 = 0, }
struct Cu { c: i64 = 0, }

fn vol(x: const Sq&) -> i64 {
    return x.s * x.s;
}

fn vol(x: const Cu&) -> i64 {
    return x.c * x.c * x.c;
}

fn vols(n: i64) -> i64 {
    let q = Sq { s: n };
    let c = Cu { c: n };
    return vol(q) * 1000 + vol(c);
}

// A cast of a literal expression, whose type Lean cannot infer: i64.
fn low_mask(k: i64) -> u8 {
    return (255 % (1 << k)) as! u8;
}

fn main() {
    print("emod ", emod(-7, 3));
    print("tdiv ", tdiv(-7, 3));
    print("gcd ", gcd(12, 18));
    let q, r = divmod(7, 3);
    print("divmod ", q, " ", r);
    print("add ", add(2147483647, 1));
    print("abs_diff ", abs_diff(3, 10));
    print("clamp1 ", clamp(250, 10, 100));
    print("clamp2 ", clamp(5, 20, 10));
    print("widen ", widen(-1));
    print("trunc ", trunc(300));
    print("mix ", mix(0x12345678, 0x0f0f0f0f));
    var c: i64 = 0;
    print("widen_ref ", widen_ref(c), " ", c);
    print("vols ", vols(2));
    print("low_mask ", low_mask(3));
}
