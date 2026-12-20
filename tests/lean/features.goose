// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: widen_ok
// CHECK: struct_enum_ok
// CHECK: const_ok
// CHECK: for_ok
// CHECK: sc_ok
// CHECK: slice_ref_ok
// CHECK: buf_ok
// CHECK: debug_add_ok
// CHECK: debug_cast_ok
// CHECK: filter_ok
// CHECK: call_sc_arg_ok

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

fn check_emit(
    src:    const u8[:],
    needle: const u8[:],
    label:  const u8[:],
    opts:   const hiss::EmitOptions&,
) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source_opts("inline.goose", src, opts, out, diags);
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
    let rel = hiss::default_emit_options();
    var dbg = hiss::default_emit_options();
    dbg.debug_mode = true;
    var flt = hiss::default_emit_options();
    for b in "outer" {
        flt.fn_filter.push(b);
    }

    check_emit(
        "fn hex(b: u8) -> u32 { return b - '0'; }",
        "return (Hiss.cast (b - 48) : UInt32)",
        "widen_ok",
        rel,
    );
    check_emit(
        "enum E { A, B } struct S { x: u16 = 0, } fn mk(e: E) -> S { if e == E.A { return S { x: 1 }; } return S { x: 2 }; }",
        "inductive E where",
        "struct_enum_ok",
        rel,
    );
    check_emit(
        "const K: u32 = 42; fn get_k() -> u32 { return K; }",
        "def K : UInt32 := 42",
        "const_ok",
        rel,
    );
    check_emit(
        "fn sum_n(n: u32) -> i64 { var s: i64 = 0; for i in 0..n { s += i; } return s; }",
        "Hiss.rangeCount (0) (Hiss.cast (n) : Int64)",
        "for_ok",
        rel,
    );
    check_emit(
        "fn gd(a: i32, b: i32) -> bool { return b != 0 && (a / b) > 1; }",
        "Hiss.div (a) (b)",
        "sc_ok",
        rel,
    );
    check_emit(
        "fn rd(s: const u8[:], pos: i64&) -> u8, bool { guard pos >= 0 && pos < s.len else { return 0, false; } let b = s[pos]; pos += 1; return b, true; }",
        "Res (UInt8 × Bool × Int64) := do",
        "slice_ref_ok",
        rel,
    );
    check_emit(
        "fn push1(out: u8[>..]&, b: u8) { out.push(b); }",
        "out := out.push (b)",
        "buf_ok",
        rel,
    );
    check_emit(
        "fn add(a: i32, b: i32) -> i32 { return a + b; }",
        "(← Hiss.addChecked a b)",
        "debug_add_ok",
        dbg,
    );
    check_emit(
        "fn nar(x: i64) -> u8 { return x as u8; }",
        "Hiss.castChecked x : Res UInt8",
        "debug_cast_ok",
        dbg,
    );
    check_emit(
        "fn helper(x: i32) -> i32 { return x + 1; } fn outer(x: i32) -> i32 { return helper(x); } fn ignored(x: f32) -> f32 { return x; }",
        "def outer",
        "filter_ok",
        flt,
    );
    check_emit(
        "fn sink(c: bool) {} fn caller(a: i32, b: i32) { sink(b != 0 && (a / b) > 0); }",
        "let _h0 ← if",
        "call_sc_arg_ok",
        rel,
    );
}
