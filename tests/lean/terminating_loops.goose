// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: range_up_ok
// CHECK: range_down_ok
// CHECK: range_inclusive_down_ok
// CHECK: range_inclusive_up_ok
// CHECK: range_step_first_ok
// CHECK: rec_return_ok
// CHECK: rec_return_call_site_ok
// CHECK: rec_rest_ok
// CHECK: rec_break_ok
// CHECK: rec_continue_ok
// CHECK: rec_down_ok
// CHECK: rec_nested_return_ok
// CHECK: rec_ref_param_ok
// CHECK: rec_return_value_parenthesized_ok
// CHECK: step_two_kept_ok
// CHECK: double_step_kept_ok
// CHECK: bound_written_kept_ok
// CHECK: not_equal_kept_ok
// CHECK: call_bound_kept_ok
// CHECK: widened_counter_kept_ok
// CHECK: ref_written_counter_kept_ok
// CHECK: unsigned_ge_zero_kept_ok
// CHECK: defer_kept_ok
// CHECK: io_loop_kept_ok
// CHECK: joined_step_kept_ok
// CHECK: joined_step_range_ok
// CHECK: guard_else_falls_kept_ok
// CHECK: guard_no_else_kept_ok
// CHECK: self_call_in_loop_kept_ok
// CHECK: rec_to_zero_ok
// CHECK: rec_remainder_ok
// CHECK: rec_down_guard_ok
// CHECK: rec_up_else_ok
// CHECK: rec_guard_stmt_ok
// CHECK: rec_or_guard_ok
// CHECK: not_recursive_def_ok
// CHECK: two_calls_partial_ok
// CHECK: mutual_partial_ok
// CHECK: written_param_partial_ok
// CHECK: unguarded_partial_ok
// CHECK: rec_across_join_ok
// CHECK: rec_guard_no_else_partial_ok
// CHECK: loop_name_primed_ok

// Counted `while` loops and decreasing recursion (goose_spec.md §6.4,
// §7.8). A loop whose counter steps once toward a fixed bound on every
// path round it is a `for` over its `Hiss.trips` where it is exactly a
// counted range (no `break`, `continue` or `return`, and the comparison
// its whole condition), else a `let rec` whose `termination_by` is the
// trips. A recursive function whose argument goes down by one under a
// guard, up by one under one, or is replaced by a remainder by it is a
// `def` with `termination_by` it. Every other loop and recursion is
// written as before.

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

fn check_io_emit(src: const u8[:], needle: const u8[:], label: const u8[:]) {
    var opts = hiss::default_emit_options();
    opts.allow_io = true;
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source_opts("inline.goose", src, opts, out, diags);
    if !clean || !has_sub(out[..], needle) {
        print(label, " missing: ", needle, "\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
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

fn main() {
    // Counted ranges: a `for` over the trips, the counter stepped in it.
    check_emit(
        "fn f(n: i64) -> i64 { var i: i64 = 0; var s: i64 = 0; while i < n { s += i; i += 1; } return s; }",
        "  for _h0 in [0 : Hiss.trips i n] do\n    s := s + (i)\n    i := i + (1)\n  return s",
        "range_up_ok",
    );
    check_emit(
        "fn f(n: u32) -> u32 { var k = n; var c: u32 = 0; while k > 0 { k -= 1; c += 2; } return c; }",
        "  for _h0 in [0 : Hiss.trips 0 k] do\n    k := k - (1)",
        "range_down_ok",
    );
    // An inclusive bound moved by one where the type keeps it from wrapping.
    check_emit(
        "fn f(n: i32) -> i32 { var k = n; var t: i32 = 0; while k >= 0 { t += k; k--; } return t; }",
        "  for _h0 in [0 : Hiss.trips (-1) k] do",
        "range_inclusive_down_ok",
    );
    check_emit(
        "fn f(n: u8) -> u8 { var i = n; var t: u8 = 0; while i <= 9 { t ^= i; i += 1; } return t; }",
        "  for _h0 in [0 : Hiss.trips i 10] do",
        "range_inclusive_up_ok",
    );
    check_emit(
        "fn f(n: i64) -> i64 { var i: i64 = 0; var s: i64 = 0; while n > i { i = i + 1; s += i; } return s; }",
        "  for _h0 in [0 : Hiss.trips i n] do\n    i := i + 1\n    s := s + (i)",
        "range_step_first_ok",
    );

    // A recursion: a `return`, a condition with more after the comparison,
    // `break`, `continue`, counting down, nested loops, a reference
    // parameter in the state.
    let index_of = "fn f(xs: const u8[:], b: u8) -> i64 { var i: i64 = 0; while i < xs.len { if xs[i] == b { return i; } i += 1; } return -1; }";
    check_emit(
        index_of,
        "  let rec _loop0 (i : type_of% i) : Res (Option (Int64) × type_of% i) := do\n    let mut i := i\n    if i < (Hiss.len xs) then\n      if (← Hiss.get xs i) == b then\n        return (some i, i)\n      i := i + (1)\n      return (← _loop0 i)\n    return (none, i)\n  termination_by Hiss.trips i (Hiss.len xs)\n  decreasing_by all_goals hiss_up\n",
        "rec_return_ok",
    );
    check_emit(
        index_of,
        "  let (_h1, _h2) ← _loop0 i\n  i := _h2\n  if let some _h3 := _h1 then\n    return _h3\n  return -1",
        "rec_return_call_site_ok",
    );
    check_emit(
        "fn f(xs: const u8[:], b: u8) -> i64 { var i: i64 = 0; while i < xs.len && xs[i] == b { i += 1; } return i; }",
        "    if i < (Hiss.len xs) then\n      if !((← Hiss.get xs i) == b) then\n        return i\n      i := i + (1)\n      return (← _loop0 i)\n    return i",
        "rec_rest_ok",
    );
    check_emit(
        "fn f(n: i64) -> i64 { var i: i64 = 0; var t: i64 = 0; while i < n { if t > 100 { break; } t += i * i; i += 1; } return t; }",
        "      if t > 100 then\n        return (t, i)\n",
        "rec_break_ok",
    );
    check_emit(
        "fn f(n: i64) -> i64 { var i: i64 = 0; var t: i64 = 0; while i < n { i += 1; if t > n { continue; } t += i; } return t; }",
        "      if t > n then\n        return _loop0 i t\n      t := t + (i)\n      return _loop0 i t\n",
        "rec_continue_ok",
    );
    check_emit(
        "fn f(n: i64) -> i64 { var k = n; var t: i64 = 0; while 0 < k { t += k; k -= 1; if t > 1000 { break; } } return t; }",
        "  termination_by Hiss.trips 0 k\n  decreasing_by all_goals hiss_down\n",
        "rec_down_ok",
    );
    check_emit(
        "fn f(xs: const i64[:], k: i64) -> i64 { var i: i64 = 0; while i < xs.len { var j: i64 = i; while j < xs.len { if xs[i] + xs[j] == k { return i * 100 + j; } j += 1; } i += 1; } return -1; }",
        "      let (_h2, _h3) ← _loop1 j\n      j := _h3\n      if let some _h4 := _h2 then\n        return (some _h4, i)\n",
        "rec_nested_return_ok",
    );
    check_emit(
        "fn f(out: u8[>..]&, n: i64) { var i: i64 = 0; while i < n { if out.len > 6 { break; } out.push(65); i += 1; } }",
        "  let rec _loop0 (out : type_of% out) (i : type_of% i) : type_of% out × type_of% i := Id.run do\n",
        "rec_ref_param_ok",
    );
    check_emit(
        "fn f(xs: const i64[:], n: i64) -> i64 { var i: i64 = 0; while i < xs.len { if xs[i] == n { return n - 2; } if xs[i] < 0 { return -1; } i += 1; } return 0; }",
        "        return (some (n - 2), i)\n      if (← Hiss.get xs i) < 0 then\n        return (some (-1), i)\n",
        "rec_return_value_parenthesized_ok",
    );

    // Left as they were: the measure does not follow from the code.
    check_emit(
        "fn f(n: i64) -> i64 { var i: i64 = 0; var t: i64 = 0; while i < n { t += 1; i += 2; } return t; }",
        "  while i < n do\n",
        "step_two_kept_ok",
    );
    check_emit(
        "fn f(n: i64, c: bool) -> i64 { var i: i64 = 0; while i < n { i += 1; if c { i += 1; } } return i; }",
        "  while i < n do\n",
        "double_step_kept_ok",
    );
    check_emit(
        "fn f(n: i64) -> i64 { var m = n; var k: i64 = 0; while k < m { k += 1; m -= 1; } return k; }",
        "  while k < m do\n",
        "bound_written_kept_ok",
    );
    check_emit(
        "fn f(n: i64) -> i64 { var i: i64 = 0; while i != n { i += 1; } return i; }",
        "  while i != n do\n",
        "not_equal_kept_ok",
    );
    check_emit(
        "fn half(n: i64) -> i64 { return n / 2; } fn f(n: i64) -> i64 { var i: i64 = 0; while i < half(n) { i += 1; } return i; }",
        "  repeat\n",
        "call_bound_kept_ok",
    );
    check_emit(
        "fn f(n: i64) -> i32 { var i: i32 = 0; while i < n { i += 1; } return i; }",
        "  while (Hiss.cast i : Int64) < n do\n",
        "widened_counter_kept_ok",
    );
    check_emit(
        "fn bump(x: i64&) { x = x + 1; } fn f(n: i64) -> i64 { var i: i64 = 0; while i < n { bump(i); } return i; }",
        "  while i < n do\n",
        "ref_written_counter_kept_ok",
    );
    check_emit(
        "fn f(n: u8) -> u8 { var i = n; var t: u8 = 0; while i >= 0 { t += 1; if t > 9 { break; } i -= 1; } return t; }",
        "  while i >= 0 do\n",
        "unsigned_ge_zero_kept_ok",
    );
    check_emit(
        "fn f(n: i64) -> i64 { var t: i64 = 0; defer { t = 0; } var i: i64 = 0; while i < n { if t > 9 { break; } t += 1; i += 1; } return t; }",
        "  while i < n do\n",
        "defer_kept_ok",
    );
    check_io_emit(
        "fn f(n: i64) -> i64 { var i: i64 = 0; var t: i64 = 0; while i < n { print(i); if t > 9 { break; } t += 1; i += 1; } return t; }",
        "while i < n do\n",
        "io_loop_kept_ok",
    );
    // A step in a branch that reaches its end, which Lean's `do` joins
    // after the `if`: a recursion's proof would not see it; a range is fine.
    check_emit(
        "fn f(v: i64) -> i64 { var n: i64 = 8; while n > 1 { let top = (v >> (8 * (n - 1))) & 0xff; if top == 0 { n--; } else { break; } } return n; }",
        "  while n > 1 do\n",
        "joined_step_kept_ok",
    );
    check_emit(
        "fn f(n: i64, c: bool) -> i64 { var i: i64 = 0; var t: i64 = 0; while i < n { if c { i += 1; t += 2; } else { i += 1; } } return t; }",
        "  for _h0 in [0 : Hiss.trips i n] do\n",
        "joined_step_range_ok",
    );
    // A `guard` without an else, or whose else reaches its end, skips the
    // rest of the block in Goose (§6.4), which hiss writes after it.
    check_emit(
        "fn f(n: i64) -> i64 { var i: i64 = 0; while i < n { guard i != 2 else { } i += 1; } return i; }",
        "  while i < n do\n",
        "guard_else_falls_kept_ok",
    );
    check_emit(
        "fn f(n: i64) -> i64 { var i: i64 = 0; var t: i64 = 0; while i < n { i += 1; guard i != 3; t += i; } return t; }",
        "  while i < n do\n",
        "guard_no_else_kept_ok",
    );
    check_emit(
        "recursive fn f(n: i64) -> i64 { if n <= 0 { return 0; } var i: i64 = 0; var t: i64 = 0; while i < 2 { if t > 9 { break; } t += f(n - 1); i += 1; } return t; }",
        "  while i < 2 do\n",
        "self_call_in_loop_kept_ok",
    );

    // Recursive functions.
    check_emit(
        "recursive fn fact(n: u64) -> u64 { if n == 0 { return 1; } return n * fact(n - 1); }",
        "def fact (n : UInt64) : UInt64 := Id.run do\n  if n == 0 then\n    return 1\n  return n * (fact (n - 1))\ntermination_by Hiss.bits n\ndecreasing_by all_goals hiss_to_zero\n",
        "rec_to_zero_ok",
    );
    check_emit(
        "recursive fn gcd(a: u64, b: u64) -> u64 { if b == 0 { return a; } return gcd(b, a % b); }",
        "  return (← gcd b (← Hiss.emod a b))\ntermination_by Hiss.bits b\ndecreasing_by all_goals hiss_remainder\n",
        "rec_remainder_ok",
    );
    check_emit(
        "recursive fn tri(n: i64) -> i64 { if n <= 0 { return 0; } return n + tri(n - 1); }",
        "termination_by Hiss.trips 0 n\ndecreasing_by all_goals hiss_down\n",
        "rec_down_guard_ok",
    );
    check_emit(
        "recursive fn dbl(n: i64) -> i64 { if n >= 5 { return 1; } else { return dbl(n + 1) * 2; } }",
        "termination_by Hiss.trips n 5\ndecreasing_by all_goals hiss_up\n",
        "rec_up_else_ok",
    );
    check_emit(
        "recursive fn g(n: u16) -> u16 { guard n != 0 else { return 7; } return g(n - 1) + 2; }",
        "termination_by Hiss.bits n\ndecreasing_by all_goals hiss_to_zero\n",
        "rec_guard_stmt_ok",
    );
    check_emit(
        "recursive fn g(n: i32) -> i32 { if n < 1 || n > 1000 { return 0; } return n + g(n - 1); }",
        "termination_by Hiss.trips 0 n\n",
        "rec_or_guard_ok",
    );
    check_emit(
        "recursive fn g(n: i64) -> i64 { return n + 1; }",
        "\ndef g (n : Int64) : Int64 := Id.run do\n  return n + 1\n\n",
        "not_recursive_def_ok",
    );
    check_emit(
        "recursive fn fib(n: i64) -> i64 { if n < 2 { return n; } return fib(n - 1) + fib(n - 2); }",
        "partial def fib",
        "two_calls_partial_ok",
    );
    check_emit(
        "recursive fn even(n: u32) -> bool { if n == 0 { return true; } return odd(n - 1); } fn odd(n: u32) -> bool { if n == 0 { return false; } return even(n - 1); }",
        "partial def even",
        "mutual_partial_ok",
    );
    check_emit(
        "recursive fn g(var n: i64) -> i64 { if n <= 0 { return 0; } n = n - 1; return g(n - 1); }",
        "partial def g",
        "written_param_partial_ok",
    );
    check_emit(
        "recursive fn g(n: i64, c: bool) -> i64 { if c { return 0; } return g(n - 1, true); }",
        "partial def g",
        "unguarded_partial_ok",
    );
    check_emit(
        "recursive fn g(n: i64) -> i64 { var t: i64 = 0; if n <= 0 { return 0; } if n > 5 { t = 1; } else { t = 2; } return t + g(n - 1); }",
        "termination_by Hiss.trips 0 n\ndecreasing_by all_goals hiss_down\n",
        "rec_across_join_ok",
    );
    // A `guard` without an else: hiss writes the call after it to run
    // whether it holds or not, so it is no guard of the call.
    check_emit(
        "recursive fn g(n: i64) { guard n > 0; g(n - 1); }",
        "partial def g",
        "rec_guard_no_else_partial_ok",
    );

    // A Goose name spelled like a loop's `let rec` is primed.
    check_emit(
        "fn f(n: i64) -> i64 { var _loop0: i64 = 0; var i: i64 = 0; while i < n { if i > 5 { break; } _loop0 += i; i += 1; } return _loop0; }",
        "  let rec _loop0 (_loop0' : type_of% _loop0') (i : type_of% i)",
        "loop_name_primed_ok",
    );
}
