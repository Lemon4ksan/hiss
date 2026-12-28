// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
// CHECK: positional_lit_ok
// CHECK: positional_widen_ok
// CHECK: positional_pad_ok
// CHECK: positional_const_array_ok

import std;
import hiss from "../..";

fn has_sub(s: const u8[:], sub: const u8[:]) -> bool {
    guard sub.len <= s.len else { return false; }
    for i in s.len {
        let tail = s[i..];
        guard sub.len <= tail.len else { return false; }
        if tail[..sub.len] == sub {
            return true;
        }
    }
    return false;
}

fn check_emit(src: const u8[:], needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source("inline.goose", src, "", out, diags);
    if !clean {
        print(label, " skipped unexpectedly\n", diags[..], "\n", out[..]);
        exit(1);
    }
    if !has_sub(out[..], needle) {
        print(label, " missing: ", needle, "\nOUT:\n", out[..]);
        exit(1);
    }
    print(label);
}

fn main() {
    // A positional literal names its values after the fields, in declaration order.
    check_emit(
        "struct Pair { a: i64, b: bool } fn make(x: i64) -> Pair { return Pair { x, true }; }",
        "return ({ a := x, b := true } : Pair)",
        "positional_lit_ok",
    );
    check_emit(
        "struct Wide { lo: i32, hi: i64, tag: u8 = 7 } fn widen(x: i32, y: u8) -> Wide { return Wide { x, y }; }",
        "return ({ lo := x, hi := (Hiss.cast y : Int64) } : Wide)",
        "positional_widen_ok",
    );
    // Pad fields are not structure fields and take no positional value.
    check_emit(
        "struct Padded { a: u8, pad 2, b: u16 } fn padded(a: u8, b: u16) -> Padded { return Padded { a, b }; }",
        "structure Padded where\n  a : UInt8\n  b : UInt16\n  deriving DecidableEq, Repr, Inhabited\n\ndef padded (a : UInt8) (b : UInt16) : Padded := Id.run do\n  return ({ a := a, b := b } : Padded)",
        "positional_pad_ok",
    );
    check_emit(
        "struct Pair { a: i64, b: bool } let LAYOUT: Pair[2] = [Pair { 1, false }, Pair { 2, true }]; fn second() -> i64 { return LAYOUT[1].a; }",
        "def LAYOUT : Array Pair := #[({ a := 1, b := false } : Pair), ({ a := 2, b := true } : Pair)]",
        "positional_const_array_ok",
    );
}
