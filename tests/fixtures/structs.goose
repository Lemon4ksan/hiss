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
// CHECK: keep 118
// CHECK: drop 7 10
// CHECK: shape 1 2 3 true true true

// Struct and variant literals: positional, ending in `..`, and leaving out
// field defaults; translated to lean/HissTests/Gen/Structs.lean.

struct Pair { a: i64, b: bool }

struct Wide { lo: i32, hi: i64, tag: u8 = 7 }

struct Padded { a: u8, pad 2, b: u16 }

struct Reader { state: u8, err: i64, pos: i64 }

struct Inner { v: i64 = 5, w: u16 }

struct Outer { inner: Inner, n: i64, buf: u8[4], ok: bool, xs: i64[3], name: u8[>..] }

enum Gear { Low, High }

struct Car { gear: Gear, wheels: i64 = 4, n: i64 }

let BASE: i64 = 10;

let DIV: i64 = 2;

let TABLE: i64[3] = [4, 5, 6];

enum Speed { Quick, Steady }

// Defaults the structure declares.
struct Keep { a: i64 = BASE + 1, s: Speed = Speed.Steady, buf: u8[4] = [0; 4], n: i64 }

// Defaults it cannot: a literal that leaves them out is skipped (drop_omit).
struct Drop { half: i64 = BASE / DIV, first: i64 = TABLE[0], n: i64 }

enum Shape { Circle { r: i64 }, Rect { w: i64, h: i64 = 5 }, Dot }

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

fn keep() -> Keep { return Keep { n: 3 }; }

fn keep_sum() -> i64 {
    let k = keep();
    var t = k.a + k.buf.len + k.n;
    if k.s == Speed.Steady { t += 100; }
    return t;
}

fn drop_full() -> Drop { return Drop { half: 1, first: 2, n: 4 }; }

fn drop_sum(d: Drop) -> i64 { return d.half + d.first + d.n; }

fn drop_omit() -> Drop { return Drop { n: 1 }; }

fn mk_circle(r: i64) -> Shape { return Shape.Circle { r: r }; }

fn mk_rect(w: i32) -> Shape { return Shape.Rect { w, 2 }; }

fn mk_zero() -> Shape { return Shape.Circle { .. }; }

fn shape_kind(s: Shape) -> i64 {
    return match s {
        Circle c => 1,
        Rect => 2,
        Dot => 3,
    };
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
    print("keep ", keep_sum());
    print("drop ", drop_sum(drop_full()), " ", drop_sum(drop_omit()));
    print("shape ", shape_kind(mk_circle(1)), " ", shape_kind(mk_rect(3)), " ", shape_kind(Shape.Dot), " ", mk_circle(2) == mk_circle(2), " ", mk_zero() == mk_circle(0), " ", mk_rect(3) == Shape.Rect { w: 3, h: 2 });
}
