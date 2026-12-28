// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: pair 3 true
// CHECK: wide -3 200 7
// CHECK: padded 1 515
// CHECK: layout 3

// Struct literals: positional; translated to lean/HissTests/Gen/Structs.lean.

struct Pair { a: i64, b: bool }

struct Wide { lo: i32, hi: i64, tag: u8 = 7 }

struct Padded { a: u8, pad 2, b: u16 }

let LAYOUT: Pair[2] = [Pair { 1, false }, Pair { 2, true }];

fn make_pair(x: i64) -> Pair { return Pair { x, true }; }

fn widen(x: i32, y: u8) -> Wide { return Wide { x, y }; }

fn padded(a: u8, b: u16) -> Padded { return Padded { a, b }; }

fn layout_sum() -> i64 { return LAYOUT[0].a + LAYOUT[1].a; }

fn main() {
    let p = make_pair(3);
    print("pair ", p.a, " ", p.b);
    let w = widen(-3, 200);
    print("wide ", w.lo, " ", w.hi, " ", w.tag);
    let d = padded(1, 515);
    print("padded ", d.a, " ", d.b);
    print("layout ", layout_sum());
}
