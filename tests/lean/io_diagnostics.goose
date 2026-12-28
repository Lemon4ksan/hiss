// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: abort_tail_no_msg_ok
// CHECK: abort_lowered_no_msg_ok
// CHECK: io_caller_io_ok
// CHECK: io_main_entry_ok
// CHECK: io_format_ok
// CHECK: io_str_ok
// CHECK: io_exit_ok
// CHECK: io_bool_rendered_ok
// CHECK: exit_needs_io_skip_ok
// CHECK: io_float_arg_skip_ok
// CHECK: io_format_bounded_skip_ok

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

fn translate(src: const u8[:], allow_io: bool, out: u8[>..]&, diags: u8[>..]&) -> bool {
    var opts = hiss::default_emit_options();
    opts.allow_io = allow_io;
    return hiss::lean_of_source_opts("inline.goose", src, opts, out, diags);
}

fn check_emit_opts(src: const u8[:], needle: const u8[:], label: const u8[:], allow_io: bool) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    if !translate(src, allow_io, out, diags) {
        print(label, " skipped unexpectedly\n", diags[..], "\n", out[..]);
        exit(1);
    }
    if !has_sub(out[..], needle) {
        print(label, " missing: ", needle, "\nOUT:\n", out[..]);
        exit(1);
    }
    print(label);
}

fn check_skip_opts(src: const u8[:], out_needle: const u8[:], diag_needle: const u8[:], label: const u8[:], allow_io: bool) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    if translate(src, allow_io, out, diags) {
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
    // `abort(msg)` gives a value: Hiss.abort takes no message.
    check_emit_opts(
        "fn checked(n: i64) -> i64 { if n >= 0 { return n * 2; } abort(\"negative\"); }",
        "  return (← Hiss.abort)\n",
        "abort_tail_no_msg_ok",
        false,
    );
    check_emit_opts(
        "fn pick(n: i64) -> i64 { let v = if n > 0 { n } else { abort(\"no\") }; return v + 1; }",
        "    let _h1 ← Hiss.abort\n",
        "abort_lowered_no_msg_ok",
        false,
    );
    // A function that only calls one that prints runs in IO too.
    check_emit_opts(
        "fn show(n: i64) -> i64 { print(n); return n * 2; } fn twice(n: i64) -> i64 { return show(n) + show(n + 1); }",
        "def twice (n : Int64) : IO Int64 := do\n  let _ioRes ← (show ExceptT Abort IO Int64 from do\n    return (← «show» n) + (← «show» (n + 1))",
        "io_caller_io_ok",
        true,
    );
    check_emit_opts(
        "fn show(n: i64) { print(n); } fn main() { show(3); }",
        "def main : IO Unit := do\n",
        "io_main_entry_ok",
        true,
    );
    // format, str and exit, as print renders: integers and bools through toString, bytes as they are.
    check_emit_opts(
        "fn f(n: i64) -> i64 { var out: u8[>..] = []; format(out, \"n=\", n); return out.len; }",
        "  out := out ++ ((#[110, 61] : Array UInt8)) ++ (toString (n)).toUTF8.data\n",
        "io_format_ok",
        true,
    );
    check_emit_opts(
        "fn f(n: i64) -> i64 { let s = str(n, \"!\"); return s.len; }",
        "  let s := ((toString (n)).toUTF8.data ++ ((#[33] : Array UInt8)))\n",
        "io_str_ok",
        true,
    );
    check_emit_opts(
        "fn f(n: i64) { print(n); if n < 0 { exit(n); } }",
        "      IO.Process.exit (Hiss.cast (n) : UInt8)\n",
        "io_exit_ok",
        true,
    );
    check_emit_opts(
        "fn f(n: i64) { print(n > 0); }",
        "IO.println ((toString ((n > 0 : Bool))))",
        "io_bool_rendered_ok",
        true,
    );
    // exit needs IO; a value hiss would print otherwise than Goose skips the function.
    check_skip_opts(
        "fn f(n: i64) -> i64 { if n < 0 { exit(1); } return n; }",
        "-- hiss: skipped f: unsupported io builtin (use --io) exit",
        "io builtin (use --io) exit (in f)",
        "exit_needs_io_skip_ok",
        false,
    );
    check_skip_opts(
        "fn f(x: f64) { print(x); }",
        "-- hiss: skipped f: unsupported io builtin argument hiss does not render as Goose does: x",
        "io builtin argument hiss does not render as Goose does: x (in f)",
        "io_float_arg_skip_ok",
        true,
    );
    check_skip_opts(
        "fn f(n: i64) -> i64 { var b: u8[..8] = []; format(b, n); return b.len; }",
        "-- hiss: skipped f: unsupported io builtin format into a value that is not a growable byte buffer",
        "io builtin format into a value that is not a growable byte buffer (in f)",
        "io_format_bounded_skip_ok",
        true,
    );
}
