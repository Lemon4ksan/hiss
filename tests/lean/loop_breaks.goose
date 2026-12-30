// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: defer_branch_ok
// CHECK: defer_body_end_ok
// CHECK: for_ref_end_ok
// CHECK: never_falls_ok
// CHECK: valued_break_skip_ok
// CHECK: guard_else_loop_ok
// CHECK: guard_else_loop_break_ok

// A `loop` that a `break` leaves reaches its end, and so does the block it
// ends (goose_spec.md §6.4): the block's defers and a `for &x` body's
// write-back are written after it. A `loop` no `break` leaves does not.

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

fn check_skip(src: const u8[:], out_needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source("bad.goose", src, "", out, diags);
    if clean || !has_sub(out[..], out_needle) {
        print(label, " mismatch\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
}

fn main() {
    // The defers of a branch, and of a function's body, after the loop.
    check_emit(
        "fn f(c: bool, log: i64&) { if c { defer { log += 100; } loop { log += 1; break; } } log += 5; }",
        "  if c then\n    repeat\n      log := log + (1)\n      break\n    log := log + (100)\n  log := log + (5)",
        "defer_branch_ok",
    );
    check_emit(
        "fn f(log: i64&) { defer { log += 100; } loop { log += 1; break; } }",
        "    break\n  log := log + (100)\n  return log",
        "defer_body_end_ok",
    );
    // A `for &x` body ending in the loop writes its element back.
    check_emit(
        "fn f(xs: i64[:]) { for &x in xs { x = x * 10; loop { x += 1; break; } } }",
        "      break\n    xs := (xs).set! _h0 x\n  return xs",
        "for_ref_end_ok",
    );
    // A `break` of an inner loop leaves that loop only: the outer one ends
    // by its `return`, and Lean's `do` gets the value it needs after it.
    check_emit(
        "fn f(n: i64) -> i64 { var k: i64 = 0; loop { k += 1; while true { break; } if k >= n { return k; } } }",
        "      return k\n  -- unreachable: Goose loop never falls through\n  return default",
        "never_falls_ok",
    );
    // hiss drops the value a `break` gives its loop.
    check_skip(
        "fn f(n: i64) -> i64 { var i: i64 = 0; loop { i += 1; if i > n { break i * 2; } } }",
        "-- hiss: skipped f: unsupported break with a value",
        "valued_break_skip_ok",
    );
    // A guard whose else is a `loop` no `break` leaves leaves; one whose
    // loop a `break` leaves runs instead of the rest.
    check_emit(
        "fn f(c: bool, r: i64&) { guard c else { loop { r += 1; if r > 3 { return; } } } r = 9; }",
        "  if !(c) then\n    repeat",
        "guard_else_loop_ok",
    );
    check_emit(
        "fn f(c: bool, r: i64&) { guard c else { loop { r += 1; break; } } r = 9; }",
        "  if c then\n    r := 9\n  else\n    repeat",
        "guard_else_loop_break_ok",
    );
}
