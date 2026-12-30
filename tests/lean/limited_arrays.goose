// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: var_checked_ok
// CHECK: let_checked_ok
// CHECK: literal_fits_ok
// CHECK: same_capacity_fits_ok
// CHECK: larger_capacity_checked_ok
// CHECK: assign_checked_ok
// CHECK: ref_param_assign_checked_ok
// CHECK: field_assign_checked_ok
// CHECK: arg_checked_ok
// CHECK: ref_arg_unchecked_ok
// CHECK: literal_field_checked_ok
// CHECK: result_checked_ok
// CHECK: tail_checked_ok
// CHECK: field_push_checked_ok
// CHECK: field_append_checked_ok
// CHECK: unknown_capacity_assign_skip_ok
// CHECK: several_results_skip_ok

// A limited array `T[..k]` built or assigned from an array of another kind
// takes its elements and aborts past its capacity (goose_spec.md §4.2,
// §4.4, §5.3): hiss checks the value with Hiss.toBounded where it may be
// longer than `k`, and growing a limited field with Hiss.pushBounded and
// Hiss.appendBounded, as a limited variable. A `T[..]` assigned skips the
// function: its capacity is not in its type.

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

fn check_emit(src: const u8[:], needle: const u8[:], label: const u8[:], opts: const hiss::EmitOptions&) {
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

fn check_lacks(src: const u8[:], needle: const u8[:], label: const u8[:], opts: const hiss::EmitOptions&) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source_opts("inline.goose", src, opts, out, diags);
    if !clean || has_sub(out[..], needle) {
        print(label, " has: ", needle, "\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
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
    let rel = hiss::default_emit_options();

    // Built: a `var` checks after it is bound, a `let` binds the checked value.
    check_emit("fn f(s: const u8[:]) -> i64 { var b: u8[..2] = s; return b.len; }", "  let mut b : Array UInt8 := s\n  b := (← Hiss.toBounded b 2)", "var_checked_ok", rel);
    check_emit("fn f(s: const u8[:]) -> i64 { let b: u8[..2] = s; return b.len; }", "  let b : Array UInt8 := s\n  let b ← Hiss.toBounded b 2", "let_checked_ok", rel);
    // Not a value that fits: a short literal, a limited array of no larger capacity.
    check_lacks("fn f() -> i64 { var b: u8[..2] = [1, 2]; return b.len; }", "toBounded", "literal_fits_ok", rel);
    check_lacks("fn f(a: u8[..2]) -> i64 { var b: u8[..2] = []; b = a; return b.len; }", "toBounded", "same_capacity_fits_ok", rel);
    check_emit("fn f(a: u8[..3]) -> i64 { var b: u8[..2] = []; b = a; return b.len; }", "  b := a\n  b := (← Hiss.toBounded b 2)", "larger_capacity_checked_ok", rel);

    // Assigned: a variable, through a reference parameter, a field.
    check_emit("fn f(s: const u8[:]) -> i64 { var b: u8[..2] = []; b = s; return b.len; }", "  b := s\n  b := (← Hiss.toBounded b 2)", "assign_checked_ok", rel);
    check_emit("fn f(b: u8[..2]&, s: const u8[:]) { b = s; }", "def f (b : Array UInt8) (s : Array UInt8) : Res (Array UInt8) := do", "ref_param_assign_checked_ok", rel);
    check_emit(
        "struct R { tag: u8[..2], n: i64 } fn f(s: const u8[:]) -> i64 { var r = R { tag: [], n: 0 }; r.tag = s; return r.tag.len; }",
        "  r := { r with tag := (← Hiss.toBounded (s) 2) }",
        "field_assign_checked_ok",
        rel,
    );

    // Passed by value; a reference binds the array, and checks nothing.
    check_emit("fn take(b: u8[..2]) -> i64 { return b.len; } fn f(s: const u8[:]) -> i64 { return take(s); }", "  return take (← Hiss.toBounded (s) 2)", "arg_checked_ok", rel);
    check_lacks("fn put(b: u8[..2]&) { b.push(1); } fn f() -> i64 { var b: u8[..2] = []; put(b); return b.len; }", "toBounded", "ref_arg_unchecked_ok", rel);
    // A literal's field, a result, a final expression.
    check_emit(
        "struct R { tag: u8[..2], n: i64 } fn f(s: const u8[:]) -> i64 { let r = R { tag: s, n: 1 }; return r.n; }",
        "  let r := ({ tag := (← Hiss.toBounded (s) 2), n := 1 } : R)",
        "literal_field_checked_ok",
        rel,
    );
    check_emit("fn f(s: const u8[:]) -> u8[..2] { return s; }", "  let _h0 ← Hiss.toBounded (s) 2\n  return _h0", "result_checked_ok", rel);
    check_emit("fn f(s: const u8[:]) -> u8[..2] { s }", "  let _h0 ← Hiss.toBounded (s) 2\n  return _h0", "tail_checked_ok", rel);

    // Growing a limited field is checked as growing a limited variable is.
    check_emit(
        "struct R { tag: u8[..2], n: i64 } fn f() -> i64 { var r = R { tag: [], n: 0 }; r.tag.push(1); return r.tag.len; }",
        "  let _h0 ← Hiss.pushBounded r.tag (1) 2\n  r := { r with tag := _h0 }",
        "field_push_checked_ok",
        rel,
    );
    check_emit(
        "struct R { tag: u8[..2], n: i64 } fn f(s: const u8[:]) -> i64 { var r = R { tag: [], n: 0 }; r.tag.append(s); return r.tag.len; }",
        "  let _h0 ← Hiss.appendBounded r.tag (s) 2",
        "field_append_checked_ok",
        rel,
    );

    // What hiss cannot check skips the function.
    check_skip(
        "fn f(l: i32[..]&, s: const i32[:]) { l = s; }",
        "-- hiss: skipped f:",
        "assignment to a limited array of unknown capacity: l (in f)",
        "unknown_capacity_assign_skip_ok",
    );
    check_skip(
        "fn two(s: const u8[:]) -> u8[..4], bool { return s, true; } fn f(s: const u8[:]) -> i64 { var b: u8[..2] = []; var ok = false; b, ok = two(s); return b.len; }",
        "-- hiss: skipped f:",
        "several results assigned to a limited array: b (in f)",
        "several_results_skip_ok",
    );
}
