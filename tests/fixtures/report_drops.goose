// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: meters 42
// CHECK: small 44
// CHECK: swap 2 1
// CHECK: scaled 7
// CHECK: origin 7
// CHECK: mode 2
// CHECK: small 44
// CHECK: hex 51
// CHECK: zero 0
// CHECK: on true
// CHECK: addr 6
// CHECK: top true
// CHECK: wrap true
// CHECK: uninit 7

// Declarations hiss used to drop or declare wrongly: type aliases, declared
// as an `abbrev` and written as the type they name, and constants of a
// struct, an enum, a cast's or a string type, declared at that type after
// the types they name; and expressions hiss wrote at a type it did not have
// (`&x` as `~~~x`, untyped constants compared as Nat, a local without a
// value as `0`); translated to lean/HissTests/Gen/ReportDrops.lean.

type Meters = i64;

type Small = u8;

struct Pt { x: i64, y: i64 }

type Point = Pt;

type Ratio = f64;

struct Scaled { r: Ratio, n: i64 }

enum Mode { Fast, Slow }

const ORIGIN = Pt { x: 3, y: 4 };

const DEFAULT_MODE = Mode.Slow;

const SMALL = 200 as u8;

const HEX: const u8[:] = "0123";

const ZERO_PT = default<Pt>();

const ON = !false;

fn add_m(a: Meters, b: Meters) -> Meters {
    return a + b;
}

fn small_of(x: i64) -> Small {
    return x as! Small;
}

fn swap(p: Point) -> Point {
    return Pt { x: p.y, y: p.x };
}

fn scaled_n(s: Scaled) -> i64 {
    return s.n + (s.r as i64);
}

fn origin_sum() -> i64 {
    return ORIGIN.x + ORIGIN.y;
}

fn mode_code() -> i64 {
    if DEFAULT_MODE == Mode.Slow { return 2; }
    return 1;
}

// A u8 constant, not a named one: the add wraps at u8, then widens.
fn small_plus() -> u16 {
    return SMALL + 100;
}

fn hex_at(i: i64) -> u8 {
    return HEX[i];
}

fn zero_x() -> i64 {
    return ZERO_PT.x;
}

fn on() -> bool {
    return ON;
}

fn addr_plus(x: i64) -> i64 {
    let r = &x;
    return r + 1;
}

fn top_negative() -> bool {
    return (1 << 63) < 0;
}

fn max_plus_one_negative() -> bool {
    return 9223372036854775807 + 1 < 0;
}

fn uninit_n() -> i64 {
    var p: Pt;
    p = Pt { x: 7, y: 0 };
    return p.x;
}

fn main() {
    print("meters ", add_m(40, 2));
    print("small ", small_of(300));
    let q = swap(Pt { x: 1, y: 2 });
    print("swap ", q.x, " ", q.y);
    print("scaled ", scaled_n(Scaled { r: 2.5, n: 5 }));
    print("origin ", origin_sum());
    print("mode ", mode_code());
    print("small ", small_plus());
    print("hex ", hex_at(3));
    print("zero ", zero_x());
    print("on ", on());
    print("addr ", addr_plus(5));
    print("top ", top_negative());
    print("wrap ", max_plus_one_negative());
    print("uninit ", uninit_n());
}
