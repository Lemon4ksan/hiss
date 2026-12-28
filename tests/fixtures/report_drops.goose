// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: meters 42
// CHECK: small 44
// CHECK: swap 2 1
// CHECK: scaled 7

// Declarations hiss used to drop: type aliases, declared as an `abbrev`
// and written as the type they name; translated to
// lean/HissTests/Gen/ReportDrops.lean.

type Meters = i64;

type Small = u8;

struct Pt { x: i64, y: i64 }

type Point = Pt;

type Ratio = f64;

struct Scaled { r: Ratio, n: i64 }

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

fn main() {
    print("meters ", add_m(40, 2));
    print("small ", small_of(300));
    let q = swap(Pt { x: 1, y: 2 });
    print("swap ", q.x, " ", q.y);
    print("scaled ", scaled_n(Scaled { r: 2.5, n: 5 }));
}
