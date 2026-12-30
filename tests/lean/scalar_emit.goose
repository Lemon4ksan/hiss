// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: pure_ok
// CHECK: abort_ok
// CHECK: multi_ok
// CHECK: kw_ok
// CHECK: loop_ok
// CHECK: discard_ok
// CHECK: ufcs_ok
// CHECK: char_ok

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

fn check_src(src: const u8[:], needle: const u8[:], label: const u8[:], want_clean: bool) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source("inline.goose", src, "", out, diags);
    if clean != want_clean {
        print(label, " clean mismatch\n", diags[..], "\n", out[..]);
        exit(1);
    }
    if !has_sub(out[..], needle) {
        print(label, " missing: ", needle, "\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
}

fn main() {
    check_src(
        "fn add(a: i32, b: i32) -> i32 { return a + b; }",
        "def add (a : Int32) (b : Int32) : Int32 := Id.run do",
        "pure_ok",
        true,
    );
    check_src(
        "fn dv(a: i32, b: i32) -> i32 { return a / b; }",
        "return (← Hiss.div a b)",
        "abort_ok",
        true,
    );
    check_src(
        "fn pair(a: i32, b: i32) -> i32, i32 { return a / b, a % b; }",
        "Res (Int32 × Int32) := do",
        "multi_ok",
        true,
    );
    check_src(
        "fn end(a: i32) -> i32 { return a; }",
        "def «end» (a : Int32) : Int32 := Id.run do",
        "kw_ok",
        true,
    );
    check_src(
        "fn spin(n: u32) -> u32 { var x = n; while x > 0 { x--; if x == 1 { break; } } return x; }",
        "  let rec _loop0 (x : type_of% x) : type_of% x := Id.run do\n    let mut x := x\n    if x > 0 then\n      x := x - (1)\n      if x == 1 then\n        return x\n      return _loop0 x\n    return x\n  termination_by Hiss.trips 0 x\n",
        "loop_ok",
        true,
    );
    check_src(
        "fn noop(x: i32) { return; } fn caller(x: i32) { noop(x); }",
        "let _ := noop x",
        "discard_ok",
        true,
    );
    check_src(
        "fn inc(x: i32) -> i32 { return x + 1; } fn go(x: i32) -> i32 { return x.inc(); }",
        "return inc x",
        "ufcs_ok",
        true,
    );
    check_src(
        "fn ch() -> u8 { return 'A'; }",
        "return 65",
        "char_ok",
        true,
    );
}
