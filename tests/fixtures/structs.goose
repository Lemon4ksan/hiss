// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: pair 3 true
// CHECK: wide -3 200 7
// CHECK: padded 1 515
// CHECK: layout 3
// CHECK: reader 1 0 0
// CHECK: outer 14
// CHECK: car 5

// Struct literals: positional and ending in `..`; translated to
// lean/HissTests/Gen/Structs.lean.

struct Pair { a: i64, b: bool }

struct Wide { lo: i32, hi: i64, tag: u8 = 7 }

struct Padded { a: u8, pad 2, b: u16 }

struct Reader { state: u8, err: i64, pos: i64 }

struct Inner { v: i64 = 5, w: u16 }

struct Outer { inner: Inner, n: i64, buf: u8[4], ok: bool, xs: i64[3], name: u8[>..] }

enum Gear { Low, High }

struct Car { gear: Gear, wheels: i64 = 4, n: i64 }

let LAYOUT: Pair[2] = [Pair { 1, false }, Pair { 2, true }];

fn make_pair(x: i64) -> Pair { return Pair { x, true }; }

fn widen(x: i32, y: u8) -> Wide { return Wide { x, y }; }

fn padded(a: u8, b: u16) -> Padded { return Padded { a, b }; }

fn layout_sum() -> i64 { return LAYOUT[0].a + LAYOUT[1].a; }

fn reader() -> Reader { return Reader { state: 1, .. }; }

fn outer() -> Outer { return Outer { n: 2, .. }; }

fn outer_sum() -> i64 {
    let o = outer();
    return o.inner.v + o.inner.w + o.n + o.buf.len + o.name.len + o.xs.len + o.xs[2];
}

fn car() -> Car { return Car { n: 1, .. }; }

fn car_code() -> i64 {
    let c = car();
    if c.gear == Gear.Low { return c.wheels + c.n; }
    return 0;
}

fn main() {
    let p = make_pair(3);
    print("pair ", p.a, " ", p.b);
    let w = widen(-3, 200);
    print("wide ", w.lo, " ", w.hi, " ", w.tag);
    let d = padded(1, 515);
    print("padded ", d.a, " ", d.b);
    print("layout ", layout_sum());
    let r = reader();
    print("reader ", r.state, " ", r.err, " ", r.pos);
    print("outer ", outer_sum());
    print("car ", car_code());
}
