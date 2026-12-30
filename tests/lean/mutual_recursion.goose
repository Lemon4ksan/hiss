// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: mutual_pair_ok
// CHECK: mutual_res_ok
// CHECK: mutual_reached_ok
// CHECK: mutual_order_ok
// CHECK: mutual_mut_ref_ok
// CHECK: mutual_io_ok
// CHECK: mutual_io_quiet_ok
// CHECK: mutual_skip_ok
// CHECK: self_recursion_ok

// The functions of a call cycle of several (goose_spec.md §7.8) are one
// `mutual` block of `partial def`s, so that each may call those written
// after it, where the cycle comes in topological order: after the
// functions it calls, before those calling it.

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

fn check_emit_opts(src: const u8[:], needle: const u8[:], label: const u8[:], opts: const hiss::EmitOptions&) {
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

fn check_emit(src: const u8[:], needle: const u8[:], label: const u8[:]) {
    let opts = hiss::default_emit_options();
    check_emit_opts(src, needle, label, opts);
}

fn check_lacks(src: const u8[:], needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source("inline.goose", src, "", out, diags);
    if !clean || has_sub(out[..], needle) {
        print(label, " has: ", needle, "\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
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
    // Two functions, in declaration order; the second is recursive too.
    check_emit(
        "recursive fn ev(n: u32) -> bool { if n == 0 { return true; } return od(n - 1); } fn od(n: u32) -> bool { if n == 0 { return false; } return ev(n - 1); }",
        "mutual\npartial def ev (n : UInt32) : Bool := Id.run do\n  if n == 0 then\n    return true\n  return od (n - 1)\n\npartial def od (n : UInt32) : Bool := Id.run do",
        "mutual_pair_ok",
    );
    // A cycle that may abort: each of its functions in `Res`.
    check_emit(
        "recursive fn up(n: i64) -> i64 { if n <= 1 { return 0; } return down(n) + 1; } fn down(n: i64) -> i64 { return up(n / 2); }",
        "mutual\npartial def up (n : Int64) : Res Int64 := do",
        "mutual_res_ok",
    );
    // A function the cycle reaches only through another of it.
    check_emit(
        "recursive fn r(n: i64) -> i64 { if n <= 0 { return 0; } return a(n - 1) + c(n - 1); } fn a(n: i64) -> i64 { return b(n); } fn b(n: i64) -> i64 { if n <= 0 { return 1; } return r(n - 1); } fn c(n: i64) -> i64 { return b(n) * 2; }",
        "  return r (n - 1)\n\npartial def c (n : Int64) : Int64 := Id.run do\n  return (b n) * 2\n\nend\n",
        "mutual_reached_ok",
    );
    // After a function the cycle calls, before one calling it.
    check_emit(
        "fn leaf(n: i64) -> i64 { return n + 1; } recursive fn pa(n: i64) -> i64 { if n <= 0 { return leaf(n); } return pb(n - 1); } fn pb(n: i64) -> i64 { return pa(n - 1); } fn top(n: i64) -> i64 { return pa(n); }",
        "  return n + 1\n\nmutual\npartial def pa (n : Int64) : Int64 := Id.run do",
        "mutual_order_ok",
    );
    check_emit(
        "recursive fn down(n: i64, acc: i64&) { if n <= 0 { return; } acc += n; across(n - 1, acc); } fn across(n: i64, acc: i64&) { acc += 1; down(n, acc); } fn total(n: i64) -> i64 { var acc: i64 = 0; down(n, acc); return acc; }",
        "  return acc\n\nend\n\ndef total (n : Int64) : Int64 := Id.run do",
        "mutual_mut_ref_ok",
    );
    // Under --io, every function of a cycle one of whose functions prints is
    // in `IO`: each calls it, through the others.
    var io = hiss::default_emit_options();
    io.allow_io = true;
    check_emit_opts(
        "recursive fn tick(n: i64) { if n <= 0 { return; } print(n); tock(n - 1); } fn tock(n: i64) { if n <= 0 { return; } tick(n - 1); }",
        "mutual\npartial def tick (n : Int64) : IO Unit := do",
        "mutual_io_ok",
        io,
    );
    check_emit_opts(
        "recursive fn tick(n: i64) { if n <= 0 { return; } print(n); tock(n - 1); } fn tock(n: i64) { if n <= 0 { return; } tick(n - 1); }",
        "partial def tock (n : Int64) : IO Unit := do\n  let _ioRes ← (show ExceptT Abort IO Unit from do",
        "mutual_io_quiet_ok",
        io,
    );
    // Where one function of a cycle cannot be written, none is.
    check_skip(
        "recursive fn ping(n: i64) -> i64 { if n <= 0 { return 0; } return pong(n - 1) + 1; } fn pong(n: i64) -> i64 { if n > 100 { return 5 from ping; } return ping(n - 1); }",
        "-- hiss: skipped ping: unsupported calls skipped fn pong (bad.goose:1:14)\n-- hiss: skipped pong: unsupported return ... from target",
        "mutual_skip_ok",
    );
    // A function calling only itself takes no `mutual` block.
    check_lacks(
        "recursive fn fib(n: i64) -> i64 { if n < 2 { return n; } return fib(n - 1) + fib(n - 2); }",
        "mutual",
        "self_recursion_ok",
    );
}
