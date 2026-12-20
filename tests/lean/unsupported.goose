// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: float_skip_ok
// CHECK: unknown_skip_ok
// CHECK: rec_skip_ok
// CHECK: defer_skip_ok
// CHECK: caller_skip_ok
// CHECK: nonscalar_const_skip_ok
// CHECK: signed_clz_skip_ok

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

fn check_skip(src: const u8[:], out_needle: const u8[:], diag_needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source("bad.goose", src, "", out, diags);
    if clean {
        print(label, " unexpectedly clean\n", out[..]);
        exit(1);
    }
    if !has_sub(out[..], out_needle) || !has_sub(diags[..], diag_needle) {
        print(label, " mismatch\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
}

fn main() {
    check_skip(
        "fn f(x: f64) -> f64 { return x; }",
        "-- hiss: skipped f: unsupported unsupported parameter type",
        "unsupported parameter type",
        "float_skip_ok",
    );
    check_skip(
        "fn g(x: i32) { print(x); }",
        "-- hiss: skipped g: unsupported call to unknown or stdlib fn print",
        "call to unknown or stdlib fn print",
        "unknown_skip_ok",
    );
    check_skip(
        "recursive fn fact(n: i32) -> i32 { if n <= 1 { return 1; } return n * fact(n - 1); }",
        "-- hiss: skipped fact: unsupported recursive fn",
        "recursive fn",
        "rec_skip_ok",
    );
    check_skip(
        "fn h(x: i32) -> i32 { defer { return 0; }; return x; }",
        "-- hiss: skipped h: unsupported defer statement",
        "defer statement",
        "defer_skip_ok",
    );
    check_skip(
        "fn bad(x: i32) { print(x); } fn ok_caller(x: i32) -> i32 { bad(x); return x; }",
        "-- hiss: skipped ok_caller: unsupported calls skipped fn bad",
        "calls skipped fn bad",
        "caller_skip_ok",
    );
    check_skip(
        "const HEX: const u8[:] = \"0123\"; fn f(i: i64) -> u8 { return HEX[i]; }",
        "-- hiss: skipped f: unsupported non-scalar const",
        "non-scalar const",
        "nonscalar_const_skip_ok",
    );
    check_skip(
        "fn f(x: i32) -> i64 { return clz(x); }",
        "-- hiss: skipped f: unsupported call to unknown or stdlib fn clz",
        "call to unknown or stdlib fn clz",
        "signed_clz_skip_ok",
    );
}
