// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
// CHECK: pure_opaque_ok
// CHECK: pure_symbol_default_ok
// CHECK: pure_symbol_legacy_ok
// CHECK: pure_overload_ok
// CHECK: pure_result_types_ok
// CHECK: pure_recursive_caller_ok
// CHECK: pure_mut_ref_ok
// CHECK: param_named_as_type_ok
// CHECK: effects_io_ok
// CHECK: effects_mut_ref_ok
// CHECK: effects_slice_ok
// CHECK: effects_default_arg_ok
// CHECK: effects_need_io_skip_ok
// CHECK: block_members_ok
// CHECK: namespaced_ok
// CHECK: ref_param_skip_ok
// CHECK: for_binder_skip_ok
// CHECK: param_type_skip_ok
// CHECK: builtin_kept_ok
// CHECK: doc_text_safe_ok
// CHECK: report_opaque_ok
// CHECK: report_builtin_ok
// CHECK: summary_counts_ok
// CHECK: summary_io_counts_ok

// extern fns (goose_spec.md §7.10) as opaque declarations. The sources
// are strings: goose v2026.6, which builds this test, does not parse
// `extern pure fn`.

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

fn translate(src: const u8[:], allow_io: bool, out: u8[>..]&, diags: u8[>..]&) -> bool {
    var opts = hiss::default_emit_options();
    opts.allow_io = allow_io;
    return hiss::lean_of_source_opts("inline.goose", src, opts, out, diags);
}

// The translation skips nothing, and has every needle.
fn expect_emit(src: const u8[:], needles: const u8[:][:], label: const u8[:], allow_io: bool) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    if !translate(src, allow_io, out, diags) {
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
fn expect_skip(src: const u8[:], needles: const u8[:][:], label: const u8[:], allow_io: bool) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    if translate(src, allow_io, out, diags) {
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
fn expect_report(src: const u8[:], needles: const u8[:][:], label: const u8[:], allow_io: bool) {
    var pfx: u8[>..] = [];
    if arg_count() > 1 { arg(1, pfx); }
    if pfx.len == 0 {
        print("externs: run with a scratch path (goose-lit passes %t)");
        exit(1);
    }
    var last: i64 = -1;
    for i in pfx.len {
        if pfx[i] == '/' || pfx[i] == '\\' { last = i; }
    }
    var path: u8[>..] = [];
    path.append(if last >= 0 { pfx[..last] } else { "." });
    path.append("/externs_check.goose");
    assert(write_file(path[..], src));
    var opts = hiss::default_emit_options();
    opts.allow_io = allow_io;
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

// `hiss check` on a file of the test's own beside its %t: the summary line
// the CLI writes last, and whether --strict would pass (nothing left out).
fn expect_summary(src: const u8[:], allow_io: bool, want: const u8[:], want_all: bool, label: const u8[:]) {
    var pfx: u8[>..] = [];
    if arg_count() > 1 { arg(1, pfx); }
    var last: i64 = -1;
    for i in pfx.len {
        if pfx[i] == '/' || pfx[i] == '\\' { last = i; }
    }
    var path: u8[>..] = [];
    path.append(if last >= 0 { pfx[..last] } else { "." });
    path.append("/externs_summary.goose");
    assert(write_file(path[..], src));
    var opts = hiss::default_emit_options();
    opts.allow_io = allow_io;
    var report:  u8[>..] = [];
    var summary: u8[>..] = [];
    let r = hiss::check_file_run(path[..], opts, report);
    hiss::write_run_summary(r, summary);
    if !r.io_ok || summary[..] != want || r.all_translated != want_all {
        print(label, " mismatch: ", summary[..], "all translated: ", r.all_translated, "\nREPORT:\n", report[..]);
        exit(1);
    }
    print(label);
}

fn pure_cases() {
    // A pure extern is a noncomputable opaque function; its callers are
    // ordinary definitions, which the section marks noncomputable.
    expect_emit(
        "extern pure fn rotl64(x: u64, n: i64) -> u64 = \"gs_rotl64\";\nfn mix(x: u64) -> u64 { return rotl64(x, 13) ^ x; }\n",
        [
            "-- hiss: opaque rotl64: extern pure fn, C symbol gs_rotl64 (inline.goose:1:16)\n",
            "open Hiss\n-- What calls an extern pure fn has no Lean code: the section marks it noncomputable.\nnoncomputable section\nnamespace Inline\n",
            "/-- Goose `extern pure fn rotl64`, C symbol `gs_rotl64`: opaque, a function of its arguments that has no Lean implementation. -/\nnoncomputable opaque rotl64 : UInt64 → Int64 → UInt64\n",
            "def mix (x : UInt64) : UInt64 := Id.run do\n  return (rotl64 x 13) ^^^ x\n",
            "end Inline\nend\n",
        ],
        "pure_opaque_ok",
        false,
    );
    expect_emit(
        "extern pure fn floor(x: f64) -> f64;\nfn f(x: f64) -> f64 { return floor(x); }\n",
        ["C symbol `floor`", "noncomputable opaque floor : Float → Float\n"],
        "pure_symbol_default_ok",
        false,
    );
    expect_emit(
        "extern \"floorf\" pure fn floor32(x: f32) -> f32;\nfn f(x: f32) -> f32 { return floor32(x); }\n",
        ["Goose `extern pure fn floor32`, C symbol `floorf`", "noncomputable opaque floor32 : Float32 → Float32\n"],
        "pure_symbol_legacy_ok",
        false,
    );
    expect_emit(
        "extern pure fn sqrt(x: f64) -> f64 = \"gs_sqrt\";\nextern pure fn sqrt(x: f32) -> f32 = \"gs_sqrtf\";\nfn hyp(a: f64, b: f64) -> f64 { return sqrt(a * a + b * b); }\n",
        [
            "noncomputable opaque sqrt__f64 : Float → Float\n",
            "noncomputable opaque sqrt__f32 : Float32 → Float32\n",
            "  return sqrt__f64 ((a * a) + (b * b))\n",
        ],
        "pure_overload_ok",
        false,
    );
    // The result's type needs Inhabited: structures and inductives derive it.
    expect_emit(
        "struct Pt { x: i64, y: i64 }\nenum Dir { Up, Down }\nextern pure fn origin() -> Pt;\nextern pure fn dir_of(p: const Pt&) -> Dir;\nfn up() -> bool { return dir_of(origin()) == Dir.Up; }\n",
        [
            "  deriving DecidableEq, Repr, Inhabited\n",
            "noncomputable opaque origin : Pt\n",
            "noncomputable opaque dir_of : Pt → Dir\n",
        ],
        "pure_result_types_ok",
        false,
    );
    // Lean has no `noncomputable partial def`; the section marks one.
    expect_emit(
        "extern pure fn rotl64(x: u64, n: i64) -> u64;\nrecursive fn spin(n: i64, x: u64) -> u64 { if n <= 0 { return rotl64(x, 1); } return spin(n - 1, x); }\n",
        ["noncomputable section\n", "partial def spin (n : Int64) (x : UInt64) : UInt64 := Id.run do\n"],
        "pure_recursive_caller_ok",
        false,
    );
    // A pure extern writes nothing through its parameters, so a reference
    // parameter may be passed on; the result keeps it, as for any function.
    expect_emit(
        "extern pure fn peek(x: u64&) -> u64;\nfn via(k: u64&) -> u64 { return peek(k); }\n",
        ["noncomputable opaque peek : UInt64 → UInt64 × UInt64\n", "def via (k : UInt64) : UInt64 × UInt64 := Id.run do\n"],
        "pure_mut_ref_ok",
        false,
    );
    // The type is written with arrows: a binder `(tree : tree)` would shadow
    // the type in the rest of the signature.
    expect_emit(
        "struct tree { root: i64 }\nextern pure fn depth(tree: const tree&) -> tree;\nfn d(t: tree) -> i64 { return depth(t).root; }\n",
        ["noncomputable opaque depth : tree → tree\n"],
        "param_named_as_type_ok",
        false,
    );
}

fn effects_cases() {
    // An extern without `pure` is an IO action that throws when evaluated,
    // and its callers are IO: no noncomputable section for these.
    let clock = "extern fn clock_ns() -> i64 = \"gs_os_clock_ns\";\nfn elapsed(t0: i64) -> i64 { return clock_ns() - t0; }\n";
    expect_emit(
        clock,
        [
            "-- hiss: opaque clock_ns: extern fn with effects, an IO action, C symbol gs_os_clock_ns (inline.goose:1:11)\n",
            "private def clock_ns.unavailable : IO Int64 :=\n  throw (IO.userError \"hiss: extern fn clock_ns (C symbol gs_os_clock_ns) has no Lean implementation\")\n",
            "@[implemented_by clock_ns.unavailable] opaque clock_ns : IO Int64\n",
            "def elapsed (t0 : Int64) : IO Int64 := do\n  let _ioRes ← (show ExceptT Abort IO Int64 from do\n    return (← clock_ns) - t0\n",
        ],
        "effects_io_ok",
        true,
    );
    expect_emit(
        "extern fn mul_wide(a: u64, b: u64, lo: u64&) -> u64 = \"gslc_mul_wide\";\nfn mul128(a: u64, b: u64) -> u64, u64 { var lo: u64 = 0; let hi = mul_wide(a, b, lo); return hi, lo; }\n",
        [
            "private def mul_wide.unavailable : UInt64 → UInt64 → UInt64 → IO (UInt64 × UInt64) :=\n  fun _ _ _ => throw",
            "opaque mul_wide : UInt64 → UInt64 → UInt64 → IO (UInt64 × UInt64)\n",
            "    let (hi, _h0) ← mul_wide a b lo\n    lo := _h0\n",
        ],
        "effects_mut_ref_ok",
        true,
    );
    expect_emit(
        "extern fn fill(out: u8[:]) -> i64 = \"gs_fill\";\nfn filled() -> i64 { var buf: u8[4] = [0, 0, 0, 0]; return fill(buf); }\n",
        ["opaque fill : Array UInt8 → IO (Int64 × Array UInt8)\n", "← fill"],
        "effects_slice_ok",
        true,
    );
    expect_emit(
        "extern fn sleep_ms(ms: i64, jitter: i64 = 0) = \"gs_os_sleep_ms\";\nfn nap() { sleep_ms(5); }\n",
        ["opaque sleep_ms : Int64 → Int64 → IO Unit\n", "    let _ ← sleep_ms 5 0\n"],
        "effects_default_arg_ok",
        true,
    );
    expect_skip(
        clock,
        [
            "-- hiss: skipped clock_ns: unsupported extern fn with effects (use --io) (inline.goose:1:11)\n",
            "-- hiss: skipped elapsed: unsupported calls extern fn clock_ns, which has effects (use --io) (inline.goose:2:4)\n",
        ],
        "effects_need_io_skip_ok",
        false,
    );
}

fn binding_cases() {
    expect_emit(
        "extern \"m\" {\n    pure fn cbrt(x: f64) -> f64;\n    fn tick() -> u64 = \"m_tick\";\n}\nfn root3(x: f64) -> f64 { return cbrt(x); }\nfn ticks() -> u64 { return tick(); }\n",
        [
            "noncomputable opaque cbrt : Float → Float\n",
            "@[implemented_by tick.unavailable] opaque tick : IO UInt64\n",
            "(C symbol m_tick)",
            "def ticks : IO UInt64 := do\n",
        ],
        "block_members_ok",
        true,
    );
    expect_emit(
        "extern pure fn cpu_detail::clmul(a: u64, b: u64) -> u64 = \"gslc_clmul\";\nfn clmul(a: u64, b: u64) -> u64 { return cpu_detail::clmul(a, b); }\n",
        [
            "Goose `extern pure fn cpu_detail::clmul`, C symbol `gslc_clmul`",
            "noncomputable opaque cpu_detail__clmul : UInt64 → UInt64 → UInt64\n",
            "def clmul (a : UInt64) (b : UInt64) : UInt64 := Id.run do\n  return cpu_detail__clmul a b\n",
        ],
        "namespaced_ok",
        false,
    );
    // C may write past a reference into what holds its referent; an element
    // or a field is refused as a mutable argument already.
    expect_skip(
        "extern fn bump(k: u64&) -> u64;\nfn via(k: u64&) -> u64 { return bump(k); }\n",
        ["-- hiss: skipped via: unsupported reference parameter or for &x binder passed to extern fn bump (inline.goose:2:38)\n"],
        "ref_param_skip_ok",
        true,
    );
    expect_skip(
        "extern fn bump(k: u64&) -> u64;\nfn sum(xs: u64[4]) -> u64 { var a = xs; var t: u64 = 0; for &x in a { t += bump(x); } return t; }\n",
        ["unsupported reference parameter or for &x binder passed to extern fn bump"],
        "for_binder_skip_ok",
        true,
    );
    expect_skip(
        "extern fn weird(p: const u8&) -> i64;\nfn w(b: u8) -> i64 { return weird(b); }\n",
        [
            "-- hiss: skipped weird: unsupported parameter type const u8& (inline.goose:1:17)\n",
            "-- hiss: skipped w: unsupported calls skipped fn weird (inline.goose:2:4)\n",
        ],
        "param_type_skip_ok",
        true,
    );
    // An extern hiss writes as a builtin is not declared; its calls keep
    // the builtin's meaning.
    expect_emit(
        "extern pure fn popcount(x: u64) -> i64 = \"gs_popcount\";\nfn bits(x: u64) -> i64 { return popcount(x); }\n",
        ["-- hiss: builtin popcount: calls are the builtin Hiss.popcount, C symbol gs_popcount (inline.goose:1:16)\n", "  return Hiss.popcount x\n"],
        "builtin_kept_ok",
        false,
    );
    // A symbol is written into a doc comment and a string literal.
    expect_emit(
        "extern fn odd() -> i64 = \"a-/b/-c\";\nfn g() -> i64 { return odd(); }\n",
        ["C symbol `a- /b/ -c`", "(C symbol a-/b/-c) has no Lean implementation"],
        "doc_text_safe_ok",
        true,
    );
}

fn main() {
    pure_cases();
    effects_cases();
    binding_cases();
    let both = "extern pure fn rotl64(x: u64, n: i64) -> u64 = \"gs_rotl64\";\nextern fn clock_ns() -> i64 = \"gs_os_clock_ns\";\nfn mix(x: u64) -> u64 { return rotl64(x, 13) ^ x; }\nfn elapsed(t0: i64) -> i64 { return clock_ns() - t0; }\n";
    expect_report(
        both,
        ["opaque (pure) rotl64 = \"gs_rotl64\"\n", "opaque (io) clock_ns = \"gs_os_clock_ns\"\n", "ok (pure) mix\n", "ok (abort) elapsed\n"],
        "report_opaque_ok",
        true,
    );
    expect_report(
        "extern pure fn popcount(x: u64) -> i64 = \"gs_popcount\";\nfn bits(x: u64) -> i64 { return popcount(x); }\n",
        ["builtin popcount = \"gs_popcount\" (Hiss.popcount)\n", "ok (pure) bits\n"],
        "report_builtin_ok",
        false,
    );
    // An opaque extern is a function translated, an extern with effects
    // skipped without --io one left out, and a builtin one is counted apart:
    // neither of the last two is a function, and none is an omission for
    // --strict but the skipped one.
    let three = "extern pure fn rotl64(x: u64, n: i64) -> u64 = \"gs_rotl64\";\nextern pure fn popcount(x: u64) -> i64 = \"gs_popcount\";\nextern fn clock_ns() -> i64 = \"gs_os_clock_ns\";\nfn mix(x: u64) -> u64 { return rotl64(x, 13) ^ x; }\nfn bits(x: u64) -> i64 { return popcount(x); }\nfn elapsed(t0: i64) -> i64 { return clock_ns() - t0; }\n";
    expect_summary(
        three,
        false,
        "hiss: translated 3 of 5 functions (1 opaque extern); left out 2 functions; 1 builtin extern fn\n",
        false,
        "summary_counts_ok",
    );
    expect_summary(
        three,
        true,
        "hiss: translated 5 of 5 functions (2 opaque externs); nothing left out; 1 builtin extern fn\n",
        true,
        "summary_io_counts_ok",
    );
}
