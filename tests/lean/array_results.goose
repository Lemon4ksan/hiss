// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
// CHECK: single_result_ok
// CHECK: grow_shrink_result_ok
// CHECK: literal_results_ok
// CHECK: slice_result_ok
// CHECK: tail_result_ok
// CHECK: builder_and_result_ok
// CHECK: caller_uses_ok
// CHECK: caller_builder_ok
// CHECK: caller_index_ok
// CHECK: several_results_ok
// CHECK: array_second_ok
// CHECK: builder_and_results_ok
// CHECK: several_received_ok
// CHECK: several_assigned_ok
// CHECK: several_grown_ok
// CHECK: several_forwarded_ok
// CHECK: several_dropped_ok
// CHECK: first_result_let_skip_ok
// CHECK: first_result_scalar_skip_ok
// CHECK: first_result_arg_skip_ok
// CHECK: first_result_tail_skip_ok
// CHECK: ref_result_skip_ok
// CHECK: report_ok
// CHECK: first_result_report_ok

// Functions returning a growable byte array (`u8[>..]`, `u8[>..<]`), alone
// or among several results: the `Array UInt8` value the caller owns, as a
// `T[>..]` result is already. A call with several results where one value
// goes, which Goose takes as its first result, is skipped.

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

fn translate(src: const u8[:], out: u8[>..]&, diags: u8[>..]&) -> bool {
    let opts = hiss::default_emit_options();
    return hiss::lean_of_source_opts("inline.goose", src, opts, out, diags);
}

// The translation skips nothing, and has every needle.
fn expect_emit(src: const u8[:], needles: const u8[:][:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    if !translate(src, out, diags) {
        print(label, " skipped unexpectedly\n", diags[..], "\n", out[..]);
        exit(1);
    }
    for n in needles {
        if !has_sub(out[..], n) {
            print(label, " missing: ", n, "\nOUT:\n", out[..]);
            exit(1);
        }
    }
    print(label);
}

// The translation skips something; each needle is in the module or the
// diagnostics.
fn expect_skip(src: const u8[:], needles: const u8[:][:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    if translate(src, out, diags) {
        print(label, " unexpectedly clean\n", out[..]);
        exit(1);
    }
    for n in needles {
        if !has_sub(out[..], n) && !has_sub(diags[..], n) {
            print(label, " missing: ", n, "\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
            exit(1);
        }
    }
    print(label);
}

// `hiss check` on a file of the test's own beside its %t.
fn expect_report(src: const u8[:], needles: const u8[:][:], label: const u8[:]) {
    var pfx: u8[>..] = [];
    if arg_count() > 1 { arg(1, pfx); }
    if pfx.len == 0 {
        print("array_results: run with a scratch path (goose-lit passes %t)");
        exit(1);
    }
    var last: i64 = -1;
    for i in pfx.len {
        if pfx[i] == '/' || pfx[i] == '\\' { last = i; }
    }
    var path: u8[>..] = [];
    path.append(if last >= 0 { pfx[..last] } else { "." });
    path.append("/array_results_check.goose");
    assert(write_file(path[..], src));
    let opts = hiss::default_emit_options();
    var report: u8[>..] = [];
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

let LETTERS = "fn letters(first: u8, n: i64) -> u8[>..] {\n    var out: u8[>..] = [];\n    for i in n { out.push(first + (i as! u8)); }\n    return out;\n}\n";

fn callee_cases() {
    // A builder local, returned: the result is that array.
    expect_emit(
        LETTERS,
        [
            "def letters (first : UInt8) (n : Int64) : Array UInt8 := Id.run do\n  let mut out : Array UInt8 := (#[] : Array UInt8)\n",
            "    out := out.push (first + (Hiss.cast i : UInt8))\n  return out\n",
        ],
        "single_result_ok",
    );
    // A grow-shrink array, whose pop may abort.
    expect_emit(
        "fn stack(s: const u8[:]) -> u8[>..<] { var out: u8[>..<] = []; for c in s { if c == '-' { out.pop(); } else { out.push(c); } } return out; }\n",
        ["def stack (s : Array UInt8) : Res (Array UInt8) := do\n", "out := (← Hiss.pop out)\n", "  return out\n"],
        "grow_shrink_result_ok",
    );
    expect_emit(
        "fn hello() -> u8[>..] { return \"hi\"; }\nfn blank() -> u8[>..] { return []; }\n",
        [
            "def hello : Array UInt8 := Id.run do\n  return (#[104, 105] : Array UInt8)\n",
            "def blank : Array UInt8 := Id.run do\n  return (#[] : Array UInt8)\n",
        ],
        "literal_results_ok",
    );
    // A slice constructs the array (goose_spec.md §4.2); out of bounds, it aborts.
    expect_emit(
        "fn middle(s: const u8[:], lo: i64, hi: i64) -> u8[>..] { return s[lo..hi]; }\n",
        ["def middle (s : Array UInt8) (lo : Int64) (hi : Int64) : Res (Array UInt8) := do\n  return (← Hiss.slice s lo hi)\n"],
        "slice_result_ok",
    );
    expect_emit(
        "fn tailed(a: u8) -> u8[>..] { var out: u8[>..] = []; out.push(a); out }\n",
        ["def tailed (a : UInt8) : Array UInt8 := Id.run do\n", "  out := out.push (a)\n  return out\n"],
        "tail_result_ok",
    );
    // Beside a builder parameter: the result first, then the builder, as
    // for any result.
    expect_emit(
        "fn take_digits(dst: u8[>..]&, s: const u8[:]) -> u8[>..] { var rest: u8[>..] = []; for c in s { if c >= '0' && c <= '9' { dst.push(c); } else { rest.push(c); } } return rest; }\n",
        ["def take_digits (dst : Array UInt8) (s : Array UInt8) : Array UInt8 × Array UInt8 := Id.run do\n", "  return (rest, dst)\n"],
        "builder_and_result_ok",
    );
}

fn caller_cases() {
    // Bound, grown, appended, assigned, iterated, compared and passed on
    // as a slice: the array is a value, nothing to write back.
    var uses: u8[>..] = [];
    uses.append(LETTERS);
    uses.append("fn count_of(s: const u8[:], c: u8) -> i64 { var k: i64 = 0; for b in s { if b == c { k += 1; } } return k; }\n");
    uses.append("fn uses(n: i64) -> i64 {\n    let w = letters('a', n);\n    var g = letters('x', n);\n    g.push('!');\n");
    uses.append("    var out: u8[>..] = [];\n    out.append(letters('p', n));\n    out = letters('q', n);\n");
    uses.append("    var t: i64 = 0;\n    for c in letters('a', n) { t += c; }\n    if letters('a', n) == \"ab\" { t += 1; }\n");
    uses.append("    return w.len + g.len + out.len + count_of(letters('l', n), 'l') + t;\n}\n");
    expect_emit(
        uses[..],
        [
            "  let w := letters 97 n\n  let mut g := letters 120 n\n  g := g.push (33)\n",
            "  out := out ++ (letters 112 n)\n  out := letters 113 n\n",
            "  for c in letters 97 n do\n",
            "  if (letters 97 n) == (#[97, 98] : Array UInt8) then\n",
            "(count_of (letters 108 n) 108)",
        ],
        "caller_uses_ok",
    );
    // Passed on as a builder, the variable takes the builder back.
    var builder: u8[>..] = [];
    builder.append(LETTERS);
    builder.append("fn fill(dst: u8[>..]&, b: u8) { dst.push(b); }\nfn filled(n: i64) -> i64 { var g = letters('x', n); fill(g, '?'); return g.len; }\n");
    expect_emit(builder[..], ["  let mut g := letters 120 n\n  let _h0 := fill g 63\n  g := _h0\n  return Hiss.len g\n"], "caller_builder_ok");
    var index: u8[>..] = [];
    index.append(LETTERS);
    index.append("fn first_of(n: i64) -> u8 { return letters('m', n)[0]; }\n");
    expect_emit(index[..], ["def first_of (n : Int64) : Res UInt8 := do\n  return (← Hiss.get (letters 109 n) 0)\n"], "caller_index_ok");
}

let PAIR = "fn pair(a: u8) -> u8[>..], bool { var out: u8[>..] = []; out.push(a); return out, a > 3; }\n";

// Prefixed with PAIR.
fn with_pair(src: const u8[:], out: u8[>..]&) {
    out.append(PAIR);
    out.append(src);
}

fn several_cases() {
    expect_emit(PAIR, ["def pair (a : UInt8) : Array UInt8 × Bool := Id.run do\n", "  return (out, a > 3)\n"], "several_results_ok");
    expect_emit(
        "fn counted(a: u8) -> i64, u8[>..] { var out: u8[>..] = []; out.push(a); return out.len, out; }\n",
        ["def counted (a : UInt8) : Int64 × Array UInt8 := Id.run do\n", "  return (Hiss.len out, out)\n"],
        "array_second_ok",
    );
    // The results first, then the builder; the caller takes the builder back.
    expect_emit(
        "fn split_digits(dst: u8[>..]&, s: const u8[:]) -> u8[>..], i64 { var rest: u8[>..] = []; var n: i64 = 0; for c in s { if c >= '0' && c <= '9' { dst.push(c); n += 1; } else { rest.push(c); } } return rest, n; }\nfn digits(s: const u8[:]) -> i64 { var d: u8[>..] = []; let rest, n = split_digits(d, s); return d.len + rest.len + n; }\n",
        [
            "def split_digits (dst : Array UInt8) (s : Array UInt8) : Array UInt8 × Int64 × Array UInt8 := Id.run do\n",
            "  return (rest, n, dst)\n",
            "  let (rest, n, _h0) := split_digits d s\n  d := _h0\n",
        ],
        "builder_and_results_ok",
    );
    var src: u8[>..] = [];
    with_pair("fn received(a: u8) -> i64 { let b, ok = pair(a); if ok { return b.len; } return 0; }\n", src);
    expect_emit(src[..], ["  let (b, ok) := pair a\n  if ok then\n    return Hiss.len b\n"], "several_received_ok");
    src.clear();
    with_pair("fn assigned(a: u8) -> i64 { var b: u8[>..] = []; var ok = false; b, ok = pair(a); return b.len; }\n", src);
    expect_emit(src[..], ["  let (_h0, _h1) := pair a\n  b := _h0\n  ok := _h1\n"], "several_assigned_ok");
    src.clear();
    with_pair("fn grown(a: u8) -> i64 { var b, ok = pair(a); b.push(1); return b.len; }\n", src);
    expect_emit(src[..], ["  let mut (b, ok) := pair a\n  b := b.push (1)\n"], "several_grown_ok");
    src.clear();
    with_pair("fn forwarded(a: u8) -> u8[>..], bool { return pair(a); }\n", src);
    expect_emit(src[..], ["def forwarded (a : UInt8) : Array UInt8 × Bool := Id.run do\n  return pair a\n"], "several_forwarded_ok");
    // Standing alone, or bound to `_` through an `if`, the results go unused.
    src.clear();
    with_pair("fn dropped(a: u8, c: bool) -> i64 { pair(a); let _ = if c { pair(a) } else { pair(a + 1) }; return 1; }\n", src);
    expect_emit(src[..], ["  let _ := pair a\n  let _ := (if c then pair a else pair (a + 1))\n"], "several_dropped_ok");
}

// Goose takes the first result where one value goes (goose_spec.md §7.1);
// hiss would write the tuple, which Lean rejects there.
fn first_result_cases() {
    var src: u8[>..] = [];
    with_pair("fn first(a: u8) -> i64 { let b = pair(a); return b.len; }\n", src);
    expect_skip(
        src[..],
        ["-- hiss: skipped first: unsupported call with several results as a value: pair (inline.goose:2:"],
        "first_result_let_skip_ok",
    );
    expect_skip(
        "fn ipair(a: i64) -> i64, bool { return a * 2, a > 3; }\nfn twice(a: i64) -> i64 { let x = ipair(a); return x; }\n",
        ["-- hiss: skipped twice: unsupported call with several results as a value: ipair ("],
        "first_result_scalar_skip_ok",
    );
    src.clear();
    with_pair("fn count_of(s: const u8[:]) -> i64 { return s.len; }\nfn arg(a: u8) -> i64 { return count_of(pair(a)); }\nfn app(a: u8) -> i64 { var out: u8[>..] = []; out.append(pair(a)); return out.len; }\n", src);
    expect_skip(
        src[..],
        [
            "-- hiss: skipped arg: unsupported call with several results as a value: pair (",
            "-- hiss: skipped app: unsupported call with several results as a value: pair (",
        ],
        "first_result_arg_skip_ok",
    );
    // A body's final value is one value, whatever the callee gives.
    src.clear();
    with_pair("fn tail(a: u8) -> u8[>..] { pair(a) }\n", src);
    expect_skip(src[..], ["-- hiss: skipped tail: unsupported call with several results as a value: pair ("], "first_result_tail_skip_ok");
}

fn main() {
    callee_cases();
    caller_cases();
    several_cases();
    first_result_cases();
    // A reference result is still left out.
    expect_skip(
        "fn refd(b: u8[>..]&) -> u8[>..]& { return b; }\n",
        ["-- hiss: skipped refd: unsupported return type u8[>..]& ("],
        "ref_result_skip_ok",
    );
    var both: u8[>..] = [];
    both.append(LETTERS);
    both.append("fn middle(s: const u8[:], lo: i64, hi: i64) -> u8[>..] { return s[lo..hi]; }\n");
    expect_report(both[..], ["ok (pure) letters\n", "ok (abort) middle\n"], "report_ok");
    var first: u8[>..] = [];
    with_pair("fn first(a: u8) -> i64 { let b = pair(a); return b.len; }\n", first);
    expect_report(
        first[..],
        ["ok (pure) pair\n", "skip first: unsupported call with several results as a value: pair ("],
        "first_result_report_ok",
    );
}
