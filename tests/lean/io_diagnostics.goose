// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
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
// CHECK: emit_skip_reaches_caller_ok
// CHECK: emit_skip_in_check_ok
// CHECK: no_doubled_unsupported_ok
// CHECK: emit_reason_not_doubled_ok
// CHECK: qualified_symbol_named_ok
// CHECK: struct_drop_named_ok
// CHECK: struct_drop_nested_ok
// CHECK: unparsed_construct_named_ok
// CHECK: source_error_once_ok
// CHECK: skips_are_no_error_ok
// CHECK: missing_import_named_ok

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

// A file of the test's own beside its %t (the RUN line passes it), for
// hiss's file entry points.
fn scratch_file(name: const u8[:], src: const u8[:], path: u8[>..]&) {
    var pfx: u8[>..] = [];
    if arg_count() > 1 { arg(1, pfx); }
    if pfx.len == 0 {
        print("io_diagnostics: run with a scratch path (goose-lit passes %t)");
        exit(1);
    }
    var last: i64 = -1;
    for i in pfx.len {
        if pfx[i] == '/' || pfx[i] == '\\' { last = i; }
    }
    path.clear();
    path.append(if last >= 0 { pfx[..last] } else { "." });
    path.append("/");
    path.append(name);
    assert(write_file(path[..], src));
}

fn check_report(src: const u8[:], needles: const u8[:][:], label: const u8[:]) {
    var path:   u8[>..] = [];
    var report: u8[>..] = [];
    scratch_file("io_diagnostics_check.goose", src, path);
    var opts = hiss::default_emit_options();
    let io_ok, _ = hiss::check_file_opts(path[..], opts, report);
    if !io_ok {
        print(label, " could not read ", path[..], "\n", report[..]);
        exit(1);
    }
    for n in needles {
        if !has_sub(report[..], n) {
            print(label, " missing: ", n, "\nREPORT:\n", report[..]);
            exit(1);
        }
    }
    print(label);
}

fn count_sub(s: const u8[:], sub: const u8[:]) -> i64 {
    var n: i64 = 0;
    for i in s.len {
        let tail = s[i..];
        if sub.len <= tail.len && tail[..sub.len] == sub { n += 1; }
    }
    return n;
}

fn check_lacks(src: const u8[:], needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let _ = translate(src, false, out, diags);
    if has_sub(out[..], needle) || has_sub(diags[..], needle) {
        print(label, " has: ", needle, "\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
}

// hiss on a file: whether the source had errors, as the CLI's exit status
// tells, and how often `needle` is in the diagnostics.
fn run_file(name: const u8[:], src: const u8[:], follow: bool, needle: const u8[:]) -> bool, bool, i64 {
    var path:  u8[>..] = [];
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    scratch_file(name, src, path);
    var opts = hiss::default_emit_options();
    opts.follow_imports = follow;
    let r = hiss::lean_of_file_run(path[..], opts, out, diags);
    return r.io_ok, r.has_errors, count_sub(diags[..], needle);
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
    // A function skipped while being written (an assignment target) is
    // skipped before anything is written: its callers with it, and `hiss check` says so.
    let put_src = "fn put(b: u8[:], s: const u8[:]) { b[..1].move_from(s[..1]); } fn build(b: u8[:], s: const u8[:]) { put(b, s); } fn other(n: i64) -> i64 { return n + 1; }";
    check_skip_opts(
        put_src,
        "-- hiss: skipped put: unsupported assignment target (inline.goose:1:4)\n-- hiss: skipped build: unsupported calls skipped fn put (inline.goose:1:67)\nimport Hiss",
        "hiss: unsupported calls skipped fn put (in build)",
        "emit_skip_reaches_caller_ok",
        false,
    );
    let needles: const u8[:][2] = [
        "skip put: unsupported assignment target (",
        "skip build: unsupported calls skipped fn put (",
    ];
    check_report(put_src, needles[..], "emit_skip_in_check_ok");
    // Reasons are written after "unsupported ", once.
    check_lacks(
        "fn f(s: const u8[:]) -> u8[:] { return s; } fn put(b: u8[:], s: const u8[:]) { b[..1].move_from(s[..1]); }",
        "unsupported unsupported",
        "no_doubled_unsupported_ok",
    );
    check_skip_opts(
        "fn put(b: u8[:], s: const u8[:]) { b[..1].move_from(s[..1]); }",
        "-- hiss: skipped put: unsupported assignment target (",
        "hiss: unsupported assignment target (in put)",
        "emit_reason_not_doubled_ok",
        false,
    );
    // Messages name what they are about.
    check_skip_opts(
        "fn f() -> i64 { return other::LIMIT + 1; }",
        "-- hiss: skipped f: unsupported unresolved qualified symbol other::LIMIT (",
        "unresolved qualified symbol other::LIMIT (in f)",
        "qualified_symbol_named_ok",
        false,
    );
    // A struct hiss cannot declare: each function needing it names the struct, the field and its type.
    check_skip_opts(
        "struct Inner { v: i64 } struct Outer { n: i64, next: Inner? } fn get_n(o: const Outer&) -> i64 { return o.n; } fn make() -> Outer { return Outer { n: 2, .. }; }",
        "-- hiss: skipped get_n: unsupported parameter type const Outer&: field Outer.next: Inner? (inline.goose:1:72)\n-- hiss: skipped make: unsupported return type Outer: field Outer.next: Inner? (",
        "unsupported parameter type const Outer&: field Outer.next: Inner? (in get_n)",
        "struct_drop_named_ok",
        false,
    );
    check_skip_opts(
        "struct Mid { flags: u8[>..]? } struct Outer { n: i64, m: Mid } fn n_of(o: Outer) -> i64 { return o.n; }",
        "-- hiss: skipped n_of: unsupported parameter type Outer: field Mid.flags: u8[>..]? (",
        "unsupported parameter type Outer: field Mid.flags: u8[>..]? (in n_of)",
        "struct_drop_nested_ok",
        false,
    );
    check_skip_opts(
        "fn f(k: i64) -> i64 { var n: i64 = 0; if k == 2 { n += return 12; } return n; }",
        "-- hiss: skipped f: unsupported construct hiss does not parse: return 12 (",
        "construct hiss does not parse: return 12 (in f)",
        "unparsed_construct_named_ok",
        false,
    );
    // An error in the source: reported once, and the CLI exits 1 on it; skips are no error.
    // (`pure` is a keyword only before an extern's `fn`.)
    let io1, err1, n1 = run_file(
        "io_diagnostics_err.goose",
        "pure fn csqrt(x: f64) -> f64 = \"sqrt\";\nfn add(a: i64, b: i64) -> i64 { return a + b; }\n",
        false,
        "hiss: error: unrecognized top-level declaration",
    );
    if !io1 || !err1 || n1 != 1 {
        print("source_error_once_ok mismatch: ", io1, " ", err1, " ", n1);
        exit(1);
    }
    print("source_error_once_ok");
    let io2, err2, _ = run_file("io_diagnostics_skip.goose", "fn f(x: f64) { print(x); }\n", false, "");
    if !io2 || err2 {
        print("skips_are_no_error_ok mismatch: ", io2, " ", err2);
        exit(1);
    }
    print("skips_are_no_error_ok");
    let io3, err3, n3 = run_file(
        "io_diagnostics_imp.goose",
        "import io_diagnostics_nowhere;\nfn f(a: i64) -> i64 { return a; }\n",
        true,
        "hiss: warning: imported module not found: io_diagnostics_nowhere",
    );
    if !io3 || err3 || n3 != 1 {
        print("missing_import_named_ok mismatch: ", io3, " ", err3, " ", n3);
        exit(1);
    }
    print("missing_import_named_ok");
}
