// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: both 513 true 0 false
// CHECK: first 513 1026 514 513 513 true

// `binary::read_u64le` gives a value and whether it was read (Hiss.read_u64le
// : UInt64 × Bool). `let v, ok = ...`, `v, ok = ...` and `return ...` take
// both; anywhere else a call gives its first result (goose_spec.md §7.1),
// `(Hiss.read_u64le b 0).1`. Translated to lean/HissTests/Gen/FirstResult.lean.

import binary;

fn both(b: const u8[:]) -> u64, bool {
    return binary::read_u64le(b, 0);
}

fn both_assigned(b: const u8[:]) -> u64, bool {
    var v: u64 = 0;
    var ok = false;
    v, ok = binary::read_u64le(b, 0);
    return v, ok;
}

fn first_let(b: const u8[:]) -> u64 {
    let v = binary::read_u64le(b, 0);
    return v;
}

fn first_operand(b: const u8[:]) -> u64 {
    return binary::read_u64le(b, 0) * 2;
}

fn plus_one(v: u64) -> u64 { return v + 1; }

fn first_arg(b: const u8[:]) -> u64 {
    return plus_one(binary::read_u64le(b, 0));
}

fn first_assigned(b: const u8[:]) -> u64 {
    var v: u64 = 0;
    v = binary::read_u64le(b, 0);
    return v;
}

fn first_tail(b: const u8[:]) -> u64 { binary::read_u64le(b, 0) }

fn first_cond(b: const u8[:]) -> bool {
    if binary::read_u64le(b, 0) == 513 { return true; }
    return false;
}

fn main() {
    let b:     u8[8] = [1, 2, 0, 0, 0, 0, 0, 0];
    let short: u8[2] = [1, 2];
    let v, ok = both(b);
    let w, ok2 = both_assigned(short);
    print("both ", v, " ", ok, " ", w, " ", ok2);
    print("first ", first_let(b), " ", first_operand(b), " ", first_arg(b), " ", first_assigned(b), " ", first_tail(b), " ", first_cond(b));
}
