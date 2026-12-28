// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
// CHECK: alias_scalar_ok
// CHECK: alias_struct_ok
// CHECK: alias_cast_ok
// CHECK: alias_float_beq_ok
// CHECK: nested_float_beq_ok
// CHECK: alias_array_use_skip_ok
// CHECK: alias_target_skip_ok
// CHECK: alias_fn_filter_ok

import std;
import os;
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

fn translate(src: const u8[:], filter: const u8[:], out: u8[>..]&, diags: u8[>..]&) -> bool {
    var opts = hiss::default_emit_options();
    for b in filter { opts.fn_filter.push(b); }
    return hiss::lean_of_source_opts("inline.goose", src, opts, out, diags);
}

// Translated with nothing left out, the module holding `needle`.
fn check_emit(src: const u8[:], needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    if !translate(src, "", out, diags) {
        print(label, " left something out\n", diags[..], "\n", out[..]);
        exit(1);
    }
    if !has_sub(out[..], needle) {
        print(label, " missing: ", needle, "\nOUT:\n", out[..]);
        exit(1);
    }
    print(label);
}

// Translated with something left out: the module holding `out_needle` (its
// header says what) and the diagnostics `diag_needle`.
fn check_skip(src: const u8[:], out_needle: const u8[:], diag_needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    if translate(src, "", out, diags) {
        print(label, " translated unexpectedly\n", out[..]);
        exit(1);
    }
    if !has_sub(out[..], out_needle) || !has_sub(diags[..], diag_needle) {
        print(label, " mismatch\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
}

// The module lacks `needle`, translated with --fn `filter` when not empty.
fn check_lacks(src: const u8[:], filter: const u8[:], needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let _ = translate(src, filter, out, diags);
    if has_sub(out[..], needle) {
        print(label, " has: ", needle, "\nOUT:\n", out[..]);
        exit(1);
    }
    print(label);
}

fn main() {
    // A type alias is declared as an `abbrev`, for proofs; hiss writes its uses as what it names.
    check_emit(
        "type Meters = i64; fn m(x: Meters) -> Meters { return x + 1; }",
        "abbrev Meters := Int64\n\ndef m (x : Int64) : Int64 := Id.run do\n  return x + 1",
        "alias_scalar_ok",
    );
    check_emit(
        "struct P { x: i64 } type Q = P; fn f(q: Q) -> i64 { return q.x; }",
        "structure P where\n  x : Int64\n  deriving DecidableEq, Repr, Inhabited\n\nabbrev Q := P\n\ndef f (q : P) : Int64",
        "alias_struct_ok",
    );
    check_emit(
        "type Small = u8; fn f(x: i64) -> Small { return x as! Small; }",
        "def f (x : Int64) : UInt8 := Id.run do\n  return (Hiss.cast x : UInt8)",
        "alias_cast_ok",
    );
    // A float reached through an alias or a struct field derives BEq: Lean has no DecidableEq for Float.
    check_emit(
        "type Fl = f64; struct W { x: Fl } fn g(w: W) -> f64 { return w.x; }",
        "structure W where\n  x : Float\n  deriving BEq, Repr, Inhabited",
        "alias_float_beq_ok",
    );
    check_emit(
        "struct D { a: f64 } struct C { d: D } fn g(c: C) -> f64 { return c.d.a; }",
        "structure C where\n  d : D\n  deriving BEq, Repr, Inhabited",
        "nested_float_beq_ok",
    );
    // An alias of an array type is declared, but a use of it is not translated, and says so.
    check_skip(
        "type Buf = u8[4]; fn f(b: Buf) -> u8 { return b[0]; }",
        "abbrev Buf := Array UInt8",
        "hiss: unsupported parameter type Buf: alias of an array type u8[4] (in f)",
        "alias_array_use_skip_ok",
    );
    check_skip(
        "type M = i64?; fn f(m: M) -> i64 { return 0; }",
        "-- hiss: skipped f: unsupported parameter type M: alias of i64? (",
        "hiss: unsupported parameter type M: alias of i64? (in f)",
        "alias_target_skip_ok",
    );
    // --fn: only what the selected functions use, which an alias never is.
    check_lacks("type Meters = i64; fn m(x: Meters) -> Meters { return x + 1; }", "m", "abbrev", "alias_fn_filter_ok");
}
