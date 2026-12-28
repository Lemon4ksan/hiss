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
// CHECK: big_at 255 256 259
// CHECK: self_assign_ref 99 99
// CHECK: underscore_ovl 1323
// CHECK: cast_block_mask 7
// CHECK: cast_if_mask 7 1
// CHECK: cast_tilde_shift 247
// CHECK: cast_neg_bin 253
// CHECK: big_end_at 255 256 259
// CHECK: kw_struct_val 47
// CHECK: fill4 4
// CHECK: untyped_consts true true true true true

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

// An array constant of more than 256 elements: written in chunks.
let BIG_TBL: u32[260] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70,
    71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93,
    94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112,
    113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130,
    131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148,
    149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166,
    167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184,
    185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202,
    203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220,
    221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238,
    239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256,
    257, 258, 259,
];

fn big_at(i: i64) -> u32 {
    return BIG_TBL[i];
}

// Self-assigning a mut-ref variable from the call's return value must keep
// the return value rather than overwriting it with the ref writeback.
fn get4_i64(c: i64&) -> i64 {
    c += 4;
    return 99;
}

fn self_assign_ref(c: i64&) -> i64 {
    c = get4_i64(c);
    return c;
}

// Struct names differing only in `_` must not collide after overload mangling.
struct Foo_A { x: i64 = 0, }
struct FooA { x: i64 = 0, }

fn tag(a: const Foo_A&) -> i64 {
    return a.x + 10;
}

fn tag(a: const FooA&) -> i64 {
    return a.x + 20;
}

fn underscore_ovl(n: i64) -> i64 {
    let a = Foo_A { x: n };
    let b = FooA { x: n };
    return tag(a) * 100 + tag(b);
}

// Casts of untyped literal expressions through blocks, conditionals, and unary ops.
fn cast_block_mask(k: i64) -> u8 {
    return ({ 255 % (1 << k) }) as! u8;
}

fn cast_if_mask(k: i64) -> u8 {
    return (if k > 2 { 255 % (1 << k) } else { 1 }) as! u8;
}

fn cast_tilde_shift(k: i64) -> u8 {
    return (~(1 << k)) as! u8;
}

fn cast_neg_bin() -> u8 {
    return (-(1 + 2)) as! u8;
}

// Chunked array constant whose name is a Lean keyword.
let end: u32[260] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70,
    71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93,
    94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112,
    113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130,
    131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148,
    149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166,
    167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184,
    185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202,
    203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220,
    221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238,
    239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256,
    257, 258, 259,
];

fn big_end_at(i: i64) -> u32 {
    return end[i];
}

// Struct whose name is a Lean keyword.
struct section { v: i64 = 0, }

fn kw_struct_val(n: i64) -> i64 {
    let s = section { v: n };
    return s.v + 5;
}

// A bounded buffer grown past its capacity aborts.
fn fill4(n: i64) -> i64 {
    var d: u8[..4] = [];
    for i in n {
        d.push(1);
    }
    return d.len;
}

// Untyped integer constants are i64, or u64 above i64.max, and wrap as such.
let NEG_ONE = -1;
let TOP_BIT = 1 << 63;

fn wraps_to_zero() -> bool {
    var x = -1;
    x = x * 4611686018427387904;
    x = x * 4;
    return x == 0;
}

fn below_zero() -> bool {
    let x = 1 - 2;
    return x < 0;
}

fn u64_max_positive() -> bool {
    let m = 18446744073709551615;
    return m > 0;
}

fn neg_consts_below_zero() -> bool {
    return NEG_ONE < 0 && TOP_BIT < 0;
}

fn wraps_after_if(c: bool) -> bool {
    var x = if c { return false; } else { -1 };
    x = x * 4611686018427387904;
    x = x * 4;
    return x == 0;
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
    print("big_at ", big_at(255), " ", big_at(256), " ", big_at(259));
    var s: i64 = 0;
    print("self_assign_ref ", self_assign_ref(s), " ", s);
    print("underscore_ovl ", underscore_ovl(3));
    print("cast_block_mask ", cast_block_mask(3));
    print("cast_if_mask ", cast_if_mask(3), " ", cast_if_mask(1));
    print("cast_tilde_shift ", cast_tilde_shift(3));
    print("cast_neg_bin ", cast_neg_bin());
    print("big_end_at ", big_end_at(255), " ", big_end_at(256), " ", big_end_at(259));
    print("kw_struct_val ", kw_struct_val(42));
    print("fill4 ", fill4(4));
    print("untyped_consts ", wraps_to_zero(), " ", below_zero(), " ", u64_max_positive(), " ", neg_consts_below_zero(), " ", wraps_after_if(false));
}
