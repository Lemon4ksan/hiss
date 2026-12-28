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
// CHECK: const_struct_ok
// CHECK: const_enum_ok
// CHECK: const_cast_ok
// CHECK: const_bool_ok
// CHECK: const_string_typed_ok
// CHECK: const_default_ok
// CHECK: const_field_default_order_ok
// CHECK: const_call_skip_ok
// CHECK: const_div_skip_ok
// CHECK: const_chain_skip_ok
// CHECK: const_debug_skip_ok
// CHECK: const_type_skip_ok
// CHECK: const_variant_skip_ok
// CHECK: global_read_skip_ok
// CHECK: decl_struct_reported_ok
// CHECK: decl_enum_reported_ok
// CHECK: decl_generic_reported_ok
// CHECK: decl_alias_reported_ok
// CHECK: decl_const_reported_ok
// CHECK: decl_let_reported_ok
// CHECK: decl_global_reported_ok
// CHECK: extern_block_reported_ok
// CHECK: decl_fn_filter_ok
// CHECK: probe_check_ok
// CHECK: probe_summary_ok
// CHECK: summary_clean_ok
// CHECK: decl_only_not_clean_ok
// CHECK: mirror_unused_decls_ok
// CHECK: mirror_fn_filter_ok
// CHECK: mirror_follow_deps_ok
// CHECK: mirror_follow_defaults_ok
// CHECK: global_assign_reason_ok
// CHECK: global_field_assign_reason_ok
// CHECK: struct_lit_reason_ok
// CHECK: struct_lit_alias_reason_ok
// CHECK: struct_lit_enum_reason_ok
// CHECK: local_variant_reason_ok
// CHECK: unknown_type_reason_ok
// CHECK: variant_type_reason_ok
// CHECK: enum_type_reason_ok
// CHECK: cross_kind_collision_ok
// CHECK: empty_enum_reported_ok
// CHECK: addr_read_copy_ok
// CHECK: untyped_cmp_ok
// CHECK: const_untyped_cmp_ok
// CHECK: uninit_local_ok
// CHECK: elementwise_skip_ok
// CHECK: elementwise_compound_skip_ok
// CHECK: cast_bool_skip_ok
// CHECK: coro_skip_ok
// CHECK: const_if_skip_ok
// CHECK: abs_skip_ok
// CHECK: io_unknown_arg_skip_ok
// CHECK: break_value_skip_ok
// CHECK: block_break_skip_ok
// CHECK: const_for_arm_skip_ok
// CHECK: armless_match_skip_ok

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

// Translated with --mode debug, something left out, as check_skip.
fn check_skip_debug(src: const u8[:], diag_needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    var opts = hiss::default_emit_options();
    opts.debug_mode = true;
    if hiss::lean_of_source_opts("inline.goose", src, opts, out, diags) || !has_sub(diags[..], diag_needle) {
        print(label, " mismatch\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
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

// A file of the test's own beside its %t (the RUN line passes it), for
// hiss's file entry points.
fn scratch_file(name: const u8[:], src: const u8[:], path: u8[>..]&) {
    var pfx: u8[>..] = [];
    if arg_count() > 1 { arg(1, pfx); }
    if pfx.len == 0 {
        print("report_drops: run with a scratch path (goose-lit passes %t)");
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

// `hiss check` on a file: its report and what the CLI would sum up.
fn check_file(src: const u8[:], report: u8[>..]&, summary: u8[>..]&) -> hiss::RunResult {
    var path: u8[>..] = [];
    scratch_file("report_drops_check.goose", src, path);
    var opts = hiss::default_emit_options();
    let r = hiss::check_file_run(path[..], opts, report);
    if !r.io_ok {
        print("could not read ", path[..], "\n", report[..]);
        exit(1);
    }
    summary.clear();
    hiss::write_run_summary(r, summary);
    return r;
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
    // A constant is declared at its initializer's type, after the types it names, not as an Int64.
    check_emit(
        "struct Point { x: i64, y: i64 } const ORIGIN = Point { x: 0, y: 0 }; fn ox() -> i64 { return ORIGIN.x; }",
        "  deriving DecidableEq, Repr, Inhabited\n\ndef ORIGIN : Point := ({ x := 0, y := 0 } : Point)\n\ndef ox : Int64 := Id.run do\n  return ORIGIN.x",
        "const_struct_ok",
    );
    check_emit(
        "enum Mode { Fast, Slow } const DEFAULT_MODE = Mode.Slow; fn m() -> Mode { return DEFAULT_MODE; }",
        "  deriving DecidableEq, Repr, Inhabited\n\ndef DEFAULT_MODE : Mode := Mode.Slow\n",
        "const_enum_ok",
    );
    // A cast commits a constant to its type: it is no named constant, which adapts to each use.
    check_emit(
        "const SMALL = 200 as u8; fn f() -> u16 { return SMALL + 100; }",
        "def SMALL : UInt8 := (200 : UInt8)\n\ndef f : UInt16 := Id.run do\n  return (Hiss.cast (SMALL + 100) : UInt16)",
        "const_cast_ok",
    );
    check_emit("const ON = !false; fn on() -> bool { return ON; }", "def ON : Bool := !false\n", "const_bool_ok");
    check_emit(
        "const HEX: const u8[:] = \"0123\"; fn f(i: i64) -> u8 { return HEX[i]; }",
        "def HEX : Array UInt8 := (#[48, 49, 50, 51] : Array UInt8)\n",
        "const_string_typed_ok",
    );
    check_emit(
        "struct P { x: i64 = 4 } const PD = default<P>(); fn f() -> i64 { return PD.x; }",
        "def PD : P := (default : P)\n",
        "const_default_ok",
    );
    // A scalar constant a field default names comes before the structure, a struct constant after it.
    check_emit(
        "const BASE = 10; struct Def { a: i64 = BASE, b: i64 = 2 } const D = Def { b: 3 }; fn f() -> i64 { return D.a + D.b; }",
        "def BASE : Int64 := 10\n\nstructure Def where\n  a : Int64 := BASE\n  b : Int64 := 2\n  deriving DecidableEq, Repr, Inhabited\n\ndef D : Def := ({ b := 3 } : Def)\n",
        "const_field_default_order_ok",
    );
    // What a `def` cannot evaluate leaves the constant out, and a use of it names why.
    check_skip(
        "fn h(x: i64) -> i64 { return x * 2; } const CALLED = h(4); fn u() -> i64 { return CALLED; }",
        "-- hiss: skipped u: unsupported constant CALLED: initializer: call to h (inline.goose:1:83)",
        "hiss: unsupported constant CALLED: initializer: call to h (in u)",
        "const_call_skip_ok",
    );
    check_skip(
        "const D = 10 / 3; fn u() -> i64 { return D; }",
        "-- hiss: skipped u: unsupported constant D: initializer: 10 / 3, which may abort (",
        "constant D: initializer: 10 / 3, which may abort (in u)",
        "const_div_skip_ok",
    );
    check_skip(
        "fn h(x: i64) -> i64 { return x; } const C = h(1); const D = C + 1; fn u() -> i64 { return D; }",
        "-- hiss: skipped u: unsupported constant D: initializer: constant C: initializer: call to h (",
        "constant D: initializer: constant C: initializer: call to h (in u)",
        "const_chain_skip_ok",
    );
    check_skip_debug(
        "const S: i64 = 5 - 7; fn u() -> i64 { return S; }",
        "constant S: initializer: 5 - 7, which may abort (--mode debug) (in u)",
        "const_debug_skip_ok",
    );
    check_skip(
        "struct Opt { a: i64? } const O: Opt[1] = [Opt { a: 1 }]; fn u() -> i64 { return O.len; }",
        "-- hiss: skipped u: unsupported constant O: type Opt[1]: field Opt.a: i64? (",
        "constant O: type Opt[1]: field Opt.a: i64? (in u)",
        "const_type_skip_ok",
    );
    check_skip(
        "enum Tagged { Num { v: i64 }, Flag { f: bool } } const U = Tagged.Flag { f: true }; fn u() -> bool { return U == U; }",
        "-- hiss: skipped u: unsupported constant U: initializer: value of a type hiss does not translate: Tagged.Flag (",
        "constant U: initializer: value of a type hiss does not translate: Tagged.Flag (in u)",
        "const_variant_skip_ok",
    );
    check_skip(
        "var counter = 0; fn r() -> i64 { return counter; }",
        "-- hiss: skipped r: unsupported global mutable variable counter (",
        "hiss: unsupported global mutable variable counter (in r)",
        "global_read_skip_ok",
    );
    // Every declaration left out is reported, after the functions, with the keyword declaring it.
    check_skip(
        "struct Opt { a: i64? } fn f() -> i64 { return 1; }",
        "-- hiss: skipped struct Opt: unsupported field Opt.a: i64? (inline.goose:1:14)\nimport Hiss",
        "inline.goose:1:14: hiss: unsupported field Opt.a: i64? (in struct Opt)",
        "decl_struct_reported_ok",
    );
    check_skip(
        "enum E { V { v: i64? }, W } fn f() -> i64 { return 1; }",
        "-- hiss: skipped enum E: unsupported variant E.V: field v: i64? (",
        "hiss: unsupported variant E.V: field v: i64? (in enum E)",
        "decl_enum_reported_ok",
    );
    check_skip(
        "struct Gen<T> { v: T } fn f() -> i64 { return 1; }",
        "-- hiss: skipped struct Gen: unsupported generic struct (",
        "hiss: unsupported generic struct (in struct Gen)",
        "decl_generic_reported_ok",
    );
    check_skip(
        "type M = i64?; fn f() -> i64 { return 1; }",
        "-- hiss: skipped type M: unsupported aliased type i64? (",
        "hiss: unsupported aliased type i64? (in type M)",
        "decl_alias_reported_ok",
    );
    check_skip(
        "fn h(x: i64) -> i64 { return x; } const C = h(1);",
        "-- hiss: skipped const C: unsupported initializer: call to h (inline.goose:1:45)",
        "hiss: unsupported initializer: call to h (in const C)",
        "decl_const_reported_ok",
    );
    check_skip(
        "let D = 10 / 0;",
        "-- hiss: skipped let D: unsupported initializer: 10 / 0, which may abort (",
        "(in let D)",
        "decl_let_reported_ok",
    );
    check_skip(
        "var counter = 0; fn f() -> i64 { return 1; }",
        "-- hiss: skipped var counter: unsupported global mutable variable (inline.goose:1:5)",
        "inline.goose:1:5: hiss: unsupported global mutable variable (in var counter)",
        "decl_global_reported_ok",
    );
    // A function of an extern block is an extern fn as one declared alone, and its callers say so.
    check_skip(
        "extern \"c\" { fn ext_b(x: i64) -> i64; } fn call_ext() -> i64 { return ext_b(2); }",
        "-- hiss: skipped ext_b: unsupported extern fn with effects (use --io) (inline.goose:1:17)\n-- hiss: skipped call_ext: unsupported calls extern fn ext_b, which has effects (use --io) (",
        "hiss: unsupported extern fn with effects (use --io) (in ext_b)",
        "extern_block_reported_ok",
    );
    // --fn: only the selected functions, and what they use, are reported.
    check_lacks("struct Opt { a: i64? } var counter = 0; fn f() -> i64 { return 1; }", "f", "skipped", "decl_fn_filter_ok");
    // The probe this report started from: `hiss check`'s lines and the summary.
    let probe = "struct Opt { a: i64? }\nstruct Point { x: i64, y: i64 }\ntype Meters = i64;\nconst ORIGIN = Point { x: 0, y: 0 };\nconst LIMIT = 10;\nvar counter = 0;\nextern fn ext_twice(x: i64) -> i64;\nenum Mode { Fast, Slow }\n\nfn uses_opt(o: Opt) -> i64 { return 1; }\nfn uses_origin() -> i64 { return ORIGIN.x; }\nfn bump() -> i64 { counter += 1; return counter; }\nfn meters(m: Meters) -> Meters { return m + LIMIT; }\nfn pick(m: Mode) -> i64 { if m == Mode.Fast { return 1; } return 2; }\nfn ok(x: i64) -> i64 { return x + 1; }\n\nfn main() { print(ok(1), \" \", meters(2), \" \", pick(Mode.Slow), \" \", uses_opt(default<Opt>()), \" \", uses_origin(), \" \", bump()); }\n";
    var report:  u8[>..] = [];
    var summary: u8[>..] = [];
    let r = check_file(probe, report, summary);
    let lines: const u8[:][4] = [
        "ok (pure) uses_origin\nskip bump: ",
        "ok (pure) meters\nok (pure) pick\nok (pure) ok\nskip main: unsupported io builtin (use --io) print (",
        "report_drops_check.goose:17:13)\nskip struct Opt: unsupported field Opt.a: i64? (",
        "report_drops_check.goose:1:14)\nskip var counter: unsupported global mutable variable (",
    ];
    var all = !r.all_translated && !r.has_errors;
    for l in lines {
        if !has_sub(report[..], l) { all = false; }
    }
    if !all {
        print("probe_check_ok mismatch\n", report[..]);
        exit(1);
    }
    print("probe_check_ok");
    if summary[..] != "hiss: translated 4 of 8 functions; left out 4 functions, 1 struct, 1 global\n" {
        print("probe_summary_ok mismatch: ", summary[..]);
        exit(1);
    }
    print("probe_summary_ok");
    let r2 = check_file("fn ok(x: i64) -> i64 { return x + 1; }\n", report, summary);
    if !r2.all_translated || summary[..] != "hiss: translated 1 of 1 function; nothing left out\n" {
        print("summary_clean_ok mismatch: ", summary[..]);
        exit(1);
    }
    print("summary_clean_ok");
    // A declaration left out is enough for --strict to fail; it is no error.
    let r3 = check_file("var counter = 0;\nfn ok(x: i64) -> i64 { return x + 1; }\n", report, summary);
    if r3.all_translated || r3.has_errors || r3.globals_left != 1 || r3.fns_translated != 1 {
        print("decl_only_not_clean_ok mismatch: ", summary[..], report[..]);
        exit(1);
    }
    print("decl_only_not_clean_ok");
    // Every declaration hiss can translate is declared, used or not, after what it names.
    check_emit(
        "struct Unused { a: i64 } enum E { A, B } const K = 5; const L = K + 1; const S = Unused { a: L }; fn f() -> i64 { return 1; }",
        "def K : Int64 := 5\n\ndef L : Int64 := K + 1\n\nstructure Unused where\n  a : Int64\n  deriving DecidableEq, Repr, Inhabited\n\ninductive E where\n  | A\n  | B\n  deriving DecidableEq, Repr, Inhabited\n\ndef S : Unused := ({ a := L } : Unused)\n\ndef f : Int64",
        "mirror_unused_decls_ok",
    );
    check_lacks("struct Unused { a: i64 } const K = 5; fn f() -> i64 { return 1; }", "f", "Unused", "mirror_fn_filter_ok");
    // Following imports, a constant no function uses names another file's: that one is declared before it.
    var flags_path: u8[>..] = [];
    var main_path:  u8[>..] = [];
    scratch_file("rdflags.goose", "namespace flags;\nlet SIGN: u32 = 16;\nlet SEAL: u32 = 32;\n", flags_path);
    scratch_file("rdmain.goose", "import rdflags;\nlet STRONG: u32 = flags::SIGN | flags::SEAL;\nfn f() -> i64 { return 1; }\n", main_path);
    var opts = hiss::default_emit_options();
    opts.follow_imports = true;
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let io_ok, clean = hiss::lean_of_file_opts(main_path[..], opts, out, diags);
    if !io_ok || !clean || !has_sub(out[..], "def SIGN : UInt32 := 16\n\ndef SEAL : UInt32 := 32\n\ndef STRONG : UInt32 := SIGN ||| SEAL\n") {
        print("mirror_follow_deps_ok failed\n", diags[..], "\n", out[..]);
        exit(1);
    }
    print("mirror_follow_deps_ok");
    // ...and a struct of another file a declaration of the file holds has the constants its defaults name.
    var cfg_path:   u8[>..] = [];
    var main2_path: u8[>..] = [];
    scratch_file("rdcfg.goose", "namespace cfg;\nlet V12: u16 = 3;\nstruct Config { min: u16 = V12, n: i64 }\n", cfg_path);
    scratch_file("rdmain2.goose", "import rdcfg;\nstruct Holder { c: cfg::Config, k: i64 }\nfn f() -> i64 { return 1; }\n", main2_path);
    var out2:   u8[>..] = [];
    var diags2: u8[>..] = [];
    let io2, clean2 = hiss::lean_of_file_opts(main2_path[..], opts, out2, diags2);
    if !io2 || !clean2 || !has_sub(out2[..], "def V12 : UInt16 := 3\n\nstructure Config where\n  min : UInt16 := V12\n") {
        print("mirror_follow_defaults_ok failed\n", diags2[..], "\n", out2[..]);
        exit(1);
    }
    print("mirror_follow_defaults_ok");
    // Reasons name the cause: a write to a global variable is no write to an immutable binding.
    check_skip(
        "var counter = 0; fn bump() -> i64 { counter += 1; return counter; }",
        "-- hiss: skipped bump: unsupported assignment to global mutable variable counter (inline.goose:1:37)",
        "hiss: unsupported assignment to global mutable variable counter (in bump)",
        "global_assign_reason_ok",
    );
    check_skip(
        "struct P { x: i64, y: i64 } var gp: P = P { x: 1, y: 2 }; fn set_gp() { gp.x = 3; }",
        "-- hiss: skipped set_gp: unsupported assignment to global mutable variable gp (",
        "hiss: unsupported assignment to global mutable variable gp (in set_gp)",
        "global_field_assign_reason_ok",
    );
    // A struct literal says why hiss does not write it.
    check_skip(
        "struct Opt { a: i64? } fn mk() -> i64 { let b = Opt { a: 1 }; return 0; }",
        "-- hiss: skipped mk: unsupported struct literal Opt: field Opt.a: i64? (",
        "hiss: unsupported struct literal Opt: field Opt.a: i64? (in mk)",
        "struct_lit_reason_ok",
    );
    check_skip(
        "struct P { x: i64 } type Q = P; fn f() -> i64 { let q = Q { x: 1 }; return q.x; }",
        "-- hiss: skipped f: unsupported struct literal Q: type alias of P (",
        "hiss: unsupported struct literal Q: type alias of P (in f)",
        "struct_lit_alias_reason_ok",
    );
    check_skip(
        "enum T { Num { v: i64 }, Opt { o: i64? } } fn f() -> bool { return T.Num { v: 1 } == T.Num { v: 1 }; }",
        "-- hiss: skipped f: unsupported struct literal T.Num: variant T.Opt: field o: i64? (",
        "hiss: unsupported struct literal T.Num: variant T.Opt: field o: i64? (in f)",
        "struct_lit_enum_reason_ok",
    );
    check_skip(
        "enum Shape { Circle { r: i64 }, Dot } fn f() -> i64 { let c = Shape.Circle { r: 1 }; return 0; }",
        "-- hiss: skipped f: unsupported local of a variant type: Shape.Circle (",
        "hiss: unsupported local of a variant type: Shape.Circle (in f)",
        "local_variant_reason_ok",
    );
    // A type says why: unknown where it is written, a variant type, an enum hiss does not translate.
    check_skip(
        "fn f(t: const Tpm&) -> i64 { return 0; }",
        "-- hiss: skipped f: unsupported parameter type const Tpm&: unknown type Tpm (",
        "hiss: unsupported parameter type const Tpm&: unknown type Tpm (in f)",
        "unknown_type_reason_ok",
    );
    check_skip(
        "enum Shape { Circle { r: i64 }, Dot } fn f(c: Shape.Circle) -> i64 { return 0; }",
        "-- hiss: skipped f: unsupported parameter type Shape.Circle: variant type (",
        "hiss: unsupported parameter type Shape.Circle: variant type (in f)",
        "variant_type_reason_ok",
    );
    check_skip(
        "enum E { V { v: i64? }, W } fn f(e: E) -> i64 { return 0; }",
        "-- hiss: skipped f: unsupported parameter type E: variant E.V: field v: i64? (",
        "hiss: unsupported parameter type E: variant E.V: field v: i64? (in f)",
        "enum_type_reason_ok",
    );
    // Lean holds types, constants and functions in one namespace: a name two of them share
    // in two Goose namespaces is written with its namespace, whatever their kinds.
    check_emit(
        "struct root { root: i64 } fn names::root(value: i64) -> i64 { return value; } fn read(r: root) -> i64 { return r.root + names::root(1); }",
        "def names__root (value : Int64) : Int64 := Id.run do\n  return value\n\ndef read (r : root) : Int64 := Id.run do\n  return r.root + (names__root 1)",
        "cross_kind_collision_ok",
    );
    check_skip(
        "enum Empty {} fn f() -> i64 { return 1; }",
        "-- hiss: skipped enum Empty: unsupported enum without variants (",
        "hiss: unsupported enum without variants (in enum Empty)",
        "empty_enum_reported_ok",
    );
    // `&x` reads x; it was written `~~~x`, which Lean takes for the complement.
    check_emit("fn f(x: i64) -> i64 { let r = &x; return r + 1; }", "  let r := x\n  return r + 1", "addr_read_copy_ok");
    // Untyped integer constants compare as i64, not as Lean's Nat.
    check_emit("fn f() -> bool { return (1 << 63) < 0; }", "  return ((Hiss.shl 1 63) : Int64) < 0", "untyped_cmp_ok");
    check_emit("const NEG = 9223372036854775807 + 1 < 0;", "def NEG : Bool := ((9223372036854775807 + 1) : Int64) < 0\n", "const_untyped_cmp_ok");
    // A local without a value is assigned before any read: `default`, not `0`, whatever its type.
    check_emit(
        "struct Big { n: i64 } fn g() -> i64 { var b: Big; b = Big { n: 7 }; return b.n; }",
        "  let mut b : Big := default\n  b := ({ n := 7 } : Big)",
        "uninit_local_ok",
    );
    // What the emitter would write at a type it does not have is skipped instead.
    check_skip(
        "fn h(a: i64[2]) -> i64[2] { return a * 2; }",
        "-- hiss: skipped h: unsupported operator on a value hiss does not take for a number: a * 2 (",
        "operator on a value hiss does not take for a number: a * 2 (in h)",
        "elementwise_skip_ok",
    );
    check_skip(
        "fn f() { var v: i8[2] = [2, 100]; v *= 2; }",
        "-- hiss: skipped f: unsupported compound assignment to a value hiss does not take for a number: v (",
        "compound assignment to a value hiss does not take for a number: v (in f)",
        "elementwise_compound_skip_ok",
    );
    check_skip(
        "fn k(b: bool) -> u8 { return b as u8; }",
        "-- hiss: skipped k: unsupported cast of a value hiss does not take for a number: b as u8 (",
        "cast of a value hiss does not take for a number: b as u8 (in k)",
        "cast_bool_skip_ok",
    );
    // A coroutine's body and a `const if` were dropped without a word.
    check_skip(
        "coro fn gen(n: i64) yield i64 { yield n; }",
        "-- hiss: skipped gen: unsupported coro fn (",
        "hiss: unsupported coro fn (in gen)",
        "coro_skip_ok",
    );
    check_skip(
        "const DEBUG = true; fn f() -> i64 { var n: i64 = 1; const if DEBUG { n = 2; } return n; }",
        "-- hiss: skipped f: unsupported const if (",
        "hiss: unsupported const if (in f)",
        "const_if_skip_ok",
    );
    // abs and clamp, which Hiss does not define, were written as unknown functions.
    check_skip(
        "fn f(x: i64) -> i64 { return abs(x); }",
        "-- hiss: skipped f: unsupported builtin hiss does not translate: abs (",
        "builtin hiss does not translate: abs (in f)",
        "abs_skip_ok",
    );
    // An argument of a type the sema did not infer is not rendered through toString.
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    var io_opts = hiss::default_emit_options();
    io_opts.allow_io = true;
    let io_clean = hiss::lean_of_source_opts("inline.goose", "fn f(v: i16[4]) { print(12 / v); }", io_opts, out, diags);
    if io_clean || !has_sub(diags[..], "io builtin argument of a type hiss does not infer: 12 / v (in f)") {
        print("io_unknown_arg_skip_ok mismatch\n", out[..], "\n", diags[..]);
        exit(1);
    }
    print("io_unknown_arg_skip_ok");
    // A break with a value lost it; one out of a `block` expression broke the loop around it.
    check_skip(
        "fn f(c: bool) -> i64 { block { if c { break 1; } 2 } }",
        "-- hiss: skipped f: unsupported break with a value (",
        "hiss: unsupported break with a value (in f)",
        "break_value_skip_ok",
    );
    check_skip(
        "fn f(n: i64) -> i64 { var k: i64 = 0; for i in n { block { if i == 2 { break; } k += 1; } } return k; }",
        "-- hiss: skipped f: unsupported break out of a block expression (",
        "hiss: unsupported break out of a block expression (in f)",
        "block_break_skip_ok",
    );
    // A `const for` arm was pasted into Lean as Goose source.
    check_skip(
        "fn f(n: i64) -> i64 { match n { 0 => 1, const for <C> in [1, 2] { C => 2, }, _ => 3 } }",
        "-- hiss: skipped f: unsupported const for arm (",
        "hiss: unsupported const for arm (in f)",
        "const_for_arm_skip_ok",
    );
    // ...and a match whose arms are all inside one was written as its scrutinee alone.
    check_skip(
        "enum Shape { Dot, Box } fn kind(s: Shape) -> i64 { match s { const for <N, V> in variants<Shape> { V => 0, } } }",
        "-- hiss: skipped kind: unsupported match whose arms hiss does not parse (",
        "hiss: unsupported match whose arms hiss does not parse (in kind)",
        "armless_match_skip_ok",
    );
}
