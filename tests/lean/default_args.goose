// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
// CHECK: default_arg_ok
// CHECK: default_arg_const_ok
// CHECK: default_arg_two_ok
// CHECK: default_arg_shift_ok
// CHECK: default_arg_string_ok
// CHECK: default_arg_widen_ok
// CHECK: default_arg_enum_ok
// CHECK: default_arg_ufcs_ok
// CHECK: default_arg_mut_ref_ok
// CHECK: default_arg_lowered_ok
// CHECK: default_arg_written_ok
// CHECK: default_arg_call_skip_ok
// CHECK: default_arg_local_skip_ok
// CHECK: default_arg_other_ns_ok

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

fn parent_dir(path: const u8[:], out: u8[>..]&) {
    out.clear();
    var last: i64 = -1;
    for i in path.len {
        if path[i] == '/' || path[i] == '\\' { last = i; }
    }
    if last >= 0 { out.append(path[..last]); } else { out.append("."); }
}

fn join_dir(dir: const u8[:], name: const u8[:], out: u8[>..]&) {
    out.clear();
    out.append(dir);
    out.append("/");
    out.append(name);
}

fn main() {
    // A call that leaves out defaulted parameters writes their defaults.
    check_emit(
        "fn stamp(secs: i64, nsec: i64 = 0) -> i64 { return secs * 1000000000 + nsec; } fn five() -> i64 { return stamp(5); }",
        "return stamp 5 0",
        "default_arg_ok",
    );
    check_emit(
        "let LIMIT: i64 = 40; fn clip(n: i64, limit: i64 = LIMIT) -> i64 { if n > limit { return limit; } return n; } fn f(n: i64) -> i64 { return clip(n); }",
        "def LIMIT : Int64 := 40",
        "default_arg_const_ok",
    );
    check_emit(
        "fn zt(secs: i64, nsec: i64 = 0, offset: i64 = -1) -> i64 { return secs * 1000 + nsec + offset; } fn f() -> i64 { return zt(2) + zt(2, 5); }",
        "return (zt 2 0 (-1)) + (zt 2 5 (-1))",
        "default_arg_two_ok",
    );
    check_emit(
        "fn shifted(n: i64, by: i64 = 1 << 30) -> i64 { return n + by; } fn f() -> i64 { return shifted(1); }",
        "return shifted 1 (Hiss.shl 1 30)",
        "default_arg_shift_ok",
    );
    check_emit(
        "fn label_len(s: const u8[:], suffix: const u8[:] = \"\") -> i64 { return s.len + suffix.len; } fn f() -> i64 { return label_len(\"abc\"); }",
        "return label_len (#[97, 98, 99] : Array UInt8) (#[] : Array UInt8)",
        "default_arg_string_ok",
    );
    check_emit(
        "let SMALL: u8 = 7; fn widen_small(n: i64, s: i64 = SMALL) -> i64 { return n + s; } fn f() -> i64 { return widen_small(1); }",
        "return widen_small 1 (Hiss.cast SMALL : Int64)",
        "default_arg_widen_ok",
    );
    check_emit(
        "enum Level { Low, High } fn code(n: i64, l: Level = Level.High) -> i64 { if l == Level.High { return n * 2; } return n; } fn f() -> i64 { return code(5); }",
        "return code 5 Level.High",
        "default_arg_enum_ok",
    );
    check_emit(
        "fn plus(a: i64, b: i64 = 2) -> i64 { return a + b; } fn f(n: i64) -> i64 { return n.plus(); }",
        "return plus n 2",
        "default_arg_ufcs_ok",
    );
    check_emit(
        "fn grab(out: u8[>..]&, v: u8 = 7) -> i64 { out.push(v); return out.len; } fn f() -> i64 { var o: u8[>..] = []; let k = grab(o); return k; }",
        "let (k, _h0) := grab o 7",
        "default_arg_mut_ref_ok",
    );
    check_emit(
        "fn halve(a: i64, b: i64 = 2) -> i64 { return a / b; } fn f(n: i64) -> bool { return n > 0 && halve(n) == 5; }",
        "let _h1 ← halve (n) (2)",
        "default_arg_lowered_ok",
    );
    check_emit(
        "fn stamp(secs: i64, nsec: i64 = 0) -> i64 { return secs * 1000000000 + nsec; } fn f() -> i64 { return stamp(5, 7); }",
        "return stamp 5 7",
        "default_arg_written_ok",
    );
    // A default hiss cannot write inline, or that a local of the caller would
    // capture, skips the caller.
    check_skip(
        "fn three() -> i64 { return 3; } fn with_call(n: i64, d: i64 = three()) -> i64 { return n + d; } fn f() -> i64 { return with_call(1); }",
        "-- hiss: skipped f: unsupported default argument d",
        "default_arg_call_skip_ok",
    );
    check_skip(
        "let LIMIT: i64 = 40; fn clip(n: i64, limit: i64 = LIMIT) -> i64 { if n > limit { return limit; } return n; } fn f(n: i64) -> i64 { let LIMIT = 3; return clip(n) + LIMIT; }",
        "-- hiss: skipped f: unsupported default argument limit",
        "default_arg_local_skip_ok",
    );

    // A default names what the callee's namespace declares, following imports.
    var pfx: u8[>..] = [];
    if arg_count() > 1 { arg(1, pfx); } else { pfx.append("."); }
    var dir: u8[>..] = [];
    parent_dir(pfx[..], dir);
    var p_lim:  u8[>..] = [];
    var p_main: u8[>..] = [];
    join_dir(dir[..], "dflt_lim.goose", p_lim);
    join_dir(dir[..], "dflt_main.goose", p_main);
    assert(write_file(p_lim[..], "namespace lim;\nlet DECODE_LIMIT: i64 = 64;\nfn decode(n: i64, limit: i64 = DECODE_LIMIT) -> i64 { if n > limit { return limit; } return n; }\n"));
    assert(write_file(p_main[..], "import dflt_lim;\nfn cross(n: i64) -> i64 { return lim::decode(n); }\n"));
    var opts = hiss::default_emit_options();
    opts.follow_imports = true;
    opts.root_dir.clear();
    for b in dir { opts.root_dir.push(b); }
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let io_ok, clean = hiss::lean_of_file_opts(p_main[..], opts, out, diags);
    if !io_ok || !clean || !has_sub(out[..], "def DECODE_LIMIT : Int64 := 64") || !has_sub(out[..], "return decode n DECODE_LIMIT") {
        print("default_arg_other_ns_ok failed\n", diags[..], "\n", out[..]);
        exit(1);
    }
    print("default_arg_other_ns_ok");
}
