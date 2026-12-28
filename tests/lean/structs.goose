// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
// CHECK: positional_lit_ok
// CHECK: positional_widen_ok
// CHECK: positional_pad_ok
// CHECK: positional_const_array_ok
// CHECK: rest_zero_fields_ok
// CHECK: rest_zero_kinds_ok
// CHECK: rest_all_defaulted_ok
// CHECK: rest_enum_zero_ok
// CHECK: rest_enum_default_skip_ok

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

fn check_skip(src: const u8[:], needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source("inline.goose", src, "", out, diags);
    if clean {
        print(label, " translated unexpectedly\n", out[..]);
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
    // `..` gives each field without a declared default its type's default value.
    check_emit(
        "struct Reader { state: u8, err: i64, pos: i64 } fn reader() -> Reader { return Reader { state: 1, .. }; }",
        "return ({ state := 1, err := 0, pos := 0 } : Reader)",
        "rest_zero_fields_ok",
    );
    check_emit(
        "struct Inner { v: i64 = 5, w: u16 } struct Outer { inner: Inner, n: i64, buf: u8[4], ok: bool, xs: i64[3], name: u8[>..] } fn outer() -> Outer { return Outer { n: 2, .. }; }",
        "return ({ n := 2, inner := (default : Inner), buf := (Array.replicate 4 0), ok := false, xs := (Array.replicate 3 0), name := (#[] : Array UInt8) } : Outer)",
        "rest_zero_kinds_ok",
    );
    check_emit(
        "struct S { a: i64 = 1, b: bool = true } fn mk() -> S { return S { .. }; }",
        "return ({ } : S)",
        "rest_all_defaulted_ok",
    );
    // An enum's default value is its first variant; Lean's `default` of one
    // whose payload declares defaults would leave them out.
    check_emit(
        "enum Gear { Low, High } struct Car { gear: Gear, wheels: i64 = 4, n: i64 } fn car() -> Car { return Car { n: 1, .. }; }",
        "return ({ n := 1, gear := (default : Gear) } : Car)",
        "rest_enum_zero_ok",
    );
    check_skip(
        "enum Mode { Slow { gear: i64 = 3 }, Fast } struct Car { mode: Mode, wheels: i64 = 4 } fn car() -> Car { return Car { .. }; }",
        "-- hiss: skipped car: unsupported `..` field of an enum whose first variant declares defaults",
        "rest_enum_default_skip_ok",
    );
}
