// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: tail 98 0 true 121 0

// Expressions, literals and casts; translated to lean/HissTests/Gen/Expressions.lean.
fn second(m: const u8[:]) -> u8 { return m[1]; }

// A function whose body ends in an `if`: its condition and branches are typed.
fn second_or_zero(m: const u8[:]) -> u8 { if m.len >= 2 { second(m) } else { 0 } }

fn tail_wraps(c: bool) -> bool {
    if c {
        var x = -1;
        x = x * 4611686018427387904;
        x * 4 == 0
    } else {
        false
    }
}

fn tail_index(s: const u8[:], i: u32) -> u8 {
    if i < 3 { s[i] } else { 0 }
}

fn main() {
    print("tail ", second_or_zero("ab"), " ", second_or_zero("a"), " ", tail_wraps(true), " ", tail_index("xyz", 1), " ", tail_index("xyz", 7));
}
