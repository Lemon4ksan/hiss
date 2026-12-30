// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: bare_for_ok
// CHECK: bare_while_ok
// CHECK: bare_body_ok
// CHECK: else_falls_ok
// CHECK: else_value_ok
// CHECK: else_if_falls_ok
// CHECK: else_loop_falls_ok
// CHECK: else_break_ok
// CHECK: else_return_ok
// CHECK: else_abort_ok
// CHECK: else_if_leaves_ok
// CHECK: guard_last_ok
// CHECK: nested_ok
// CHECK: if_branch_ok
// CHECK: match_arm_ok
// CHECK: scope_ok
// CHECK: defer_after_ok
// CHECK: defer_body_ok
// CHECK: for_ref_bare_ok
// CHECK: for_ref_else_ok
// CHECK: cond_abort_ok
// CHECK: cond_short_ok
// CHECK: empty_rest_ok
// CHECK: empty_else_ok
// CHECK: io_ok
// CHECK: bounded_step_after_ok
// CHECK: bounded_else_write_ok
// CHECK: bounded_step_before_ok
// CHECK: block_break_skip_ok
// CHECK: scope_break_ok

// A guard guards the rest of the block it is in (goose_spec.md §6.4):
// `guard c; rest` is `if c { rest }`, and `guard c else { s } rest` is
// `if c { rest } else { s }`. hiss writes such a guard as that `if`, with
// the rest of the block inside it, unless its else leaves (`return`,
// `break`, `continue`, `abort()`): then `if !(c) then s`, the rest after.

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
    // Without an else, the rest of a loop's body runs where the condition
    // holds, and the iteration ends where it does not.
    check_emit(
        "fn f(n: i64) -> i64 { var s: i64 = 0; for i in n { guard i != 2; s += i; } return s; }",
        "    if i != 2 then\n      s := s + (i)\n  return s",
        "bare_for_ok",
    );
    check_emit(
        "fn f(n: i64) -> i64 { var j: i64 = 0; var s: i64 = 0; while j < n { j++; guard j != 3; s += j; } return s; }",
        "    j := j + (1)\n    if j != 3 then\n      s := s + (j)\n  return s",
        "bare_while_ok",
    );
    // Directly in a function's body, it ends the function.
    check_emit(
        "fn f(c: bool, r: i64&) { guard c; r = 5; }",
        "  if c then\n    r := 5\n  return r",
        "bare_body_ok",
    );
    // An else that reaches its end runs instead of the rest.
    check_emit(
        "fn f(n: i64, r: i64&) { guard n > 0 else { r = -1; } r = n * 2; }",
        "  if n > 0 then\n    r := n * 2\n  else\n    r := -1\n  return r",
        "else_falls_ok",
    );
    check_emit(
        "fn f(c: bool) -> i64 { guard c else { 3 } 4 }",
        "  if c then\n    return 4\n  else\n    return 3",
        "else_value_ok",
    );
    // An else that leaves on one path only, or after a loop whose `break`
    // leaves that loop.
    check_emit(
        "fn f(n: i64) -> i64 { var s: i64 = 0; for i in n { guard i != 2 else { if n > 5 { continue; } s += 100; } s += 1; } return s; }",
        "    if i != 2 then\n      s := s + (1)\n    else\n      if n > 5 then\n        continue\n      s := s + (100)",
        "else_if_falls_ok",
    );
    check_emit(
        "fn f(n: i64) -> i64 { var s: i64 = 0; for i in n { guard i != 2 else { while s < 9 { break; } } s += 1; } return s; }",
        "    if i != 2 then\n      s := s + (1)\n    else\n      while s < 9 do\n        break",
        "else_loop_falls_ok",
    );
    // An else that leaves: the rest follows the `if`.
    check_emit(
        "fn f() -> i64 { var k: i64 = 0; loop { k++; guard k < 3 else { break; } k += 10; } return k; }",
        "    if !(k < 3) then\n      break\n    k := k + (10)",
        "else_break_ok",
    );
    check_emit(
        "fn f(n: i64) -> i64 { guard n > 0 else { return 0; } return n * 2; }",
        "  if !(n > 0) then\n    return 0\n  return n * 2",
        "else_return_ok",
    );
    check_emit(
        "fn f(n: i64) -> i64 { guard n >= 0 else { abort(\"negative\"); } return n + 1; }",
        "  if !(n >= 0) then\n    Hiss.abort\n  return n + 1",
        "else_abort_ok",
    );
    check_emit(
        "fn f(a: bool, c: bool) -> i64 { guard c else { if a { return 1; } else { return 2; } } return 3; }",
        "      return 2\n  return 3",
        "else_if_leaves_ok",
    );
    // A guard that ends its block skips nothing.
    check_emit(
        "fn f(n: i64) -> i64 { var s: i64 = 0; for i in n { s += i; guard s < 5 else { s = 100; } } return s; }",
        "    if !(s < 5) then\n      s := 100\n  return s",
        "guard_last_ok",
    );
    // A guard in the rest of another, in a branch, in an arm, in a scope.
    check_emit(
        "fn f(n: i64) -> i64 { var s: i64 = 0; for i in n { guard i != 1; s += 1; guard i != 2 else { s += 100; } s += 10; } return s; }",
        "    if i != 1 then\n      s := s + (1)\n      if i != 2 then\n        s := s + (10)\n      else\n        s := s + (100)\n  return s",
        "nested_ok",
    );
    check_emit(
        "fn f(c: bool, d: bool) -> i64 { var s: i64 = 1; if c { guard d; s = 2; } else { s = 3; } return s; }",
        "  if c then\n    if d then\n      s := 2\n  else\n    s := 3",
        "if_branch_ok",
    );
    check_emit(
        "fn f(k: i64, d: bool) -> i64 { var s: i64 = 0; match k { 0 => { guard d; s = 5; }, _ => { s = 9; }, } return s; }",
        "    if d then\n      s := 5\n  else",
        "match_arm_ok",
    );
    check_emit(
        "fn f(c: bool) -> i64 { var s: i64 = 0; for i in 3 { s += 10; { guard c; s += 1; } } return s; }",
        "    s := s + (10)\n    if c then\n      s := s + (1)\n  return s",
        "scope_ok",
    );
    // A defer declared after the guard is in the block it skips; one in a
    // defer's body runs as its block.
    check_emit(
        "fn f(c: bool, log: i64&) { defer { log = log * 10 + 1; } guard c; defer { log = log * 10 + 2; } log = log * 10 + 3; }",
        "  if c then\n    log := (log * 10) + 3\n    log := (log * 10) + 2\n  log := (log * 10) + 1\n  return log",
        "defer_after_ok",
    );
    check_emit(
        "fn f(c: bool, log: i64&) { defer { guard c; log = log + 5; } log = log + 1; }",
        "  log := log + 1\n  if c then\n    log := log + 5\n  return log",
        "defer_body_ok",
    );
    // A `for &x` loop writes its element back on each path.
    check_emit(
        "fn f(xs: i64[:]) { for &x in xs { x = x * 10; guard x != 20; x = x + 1; } }",
        "    if x != 20 then\n      x := x + 1\n      xs := (xs).set! _h0 x\n    else\n      xs := (xs).set! _h0 x\n  return xs",
        "for_ref_bare_ok",
    );
    check_emit(
        "fn f(xs: i64[:]) { for &x in xs { x = x + 1; guard x > 2 else { x = 0; } x = x * 100; } }",
        "    if x > 2 then\n      x := x * 100\n      xs := (xs).set! _h0 x\n    else\n      x := 0\n      xs := (xs).set! _h0 x\n  return xs",
        "for_ref_else_ok",
    );
    // A condition that may abort, and one that short-circuits, are lowered
    // before the `if`.
    check_emit(
        "fn f(n: i64) -> i64 { var s: i64 = 0; for i in n { guard i % 2 == 0; s += i; } return s; }",
        "    if (← Hiss.emod i 2) == 0 then\n      s := s + (i)",
        "cond_abort_ok",
    );
    check_emit(
        "fn f(xs: const u8[:]) -> i64 { var n: i64 = 0; for i in 4 { guard i < xs.len && xs[i] > 3; n += 1; } return n; }",
        "    else pure false\n    if _h1 then\n      n := n + (1)",
        "cond_short_ok",
    );
    // A branch with nothing written in it is `pure ()`.
    check_emit(
        "fn f(c: bool) -> i64 { var s: i64 = 0; for i in 3 { s += 1; guard c; const assert(1 == 1); } return s; }",
        "    if c then\n      pure ()\n  return s",
        "empty_rest_ok",
    );
    check_emit(
        "fn f(c: bool) -> i64 { var s: i64 = 0; for i in 3 { guard c else { const assert(1 == 1); } s += 1; } return s; }",
        "    if c then\n      s := s + (1)\n    else\n      pure ()",
        "empty_else_ok",
    );
    var io = hiss::default_emit_options();
    io.allow_io = true;
    check_emit_opts(
        "fn f(n: i64) { for i in n { guard i != 1; print(i); } }",
        "      if i != 1 then\n        IO.println ((toString (i)))",
        "io_ok",
        io,
    );
    // --bounded-loops counts a loop only where every path round it steps
    // the counter: not where a guard skips the step, or its else writes the
    // counter otherwise.
    var bl = hiss::default_emit_options();
    bl.bounded_loops = true;
    check_emit_opts(
        "fn f(n: i64) -> i64 { var i: i64 = 0; var j: i64 = 0; while i < n { j += 1; guard j % 2 == 0; i += 1; } return j; }",
        "  while i < n do\n    j := j + (1)\n    if (← Hiss.emod j 2) == 0 then\n      i := i + (1)",
        "bounded_step_after_ok",
        bl,
    );
    check_emit_opts(
        "fn f(n: i64) -> i64 { var i: i64 = 0; var s: i64 = 0; while i < n { guard s != 2 else { i = 0; s += 1; continue; } i += 1; s += 1; } return s; }",
        "  while i < n do\n    if !(s != 2) then",
        "bounded_else_write_ok",
        bl,
    );
    check_emit_opts(
        "fn f(n: i64) -> i64 { var i: i64 = 0; var s: i64 = 0; while i < n { i += 1; guard i != 2; s += i; } return s; }",
        "  for _h0 in [0 : Hiss.rangeCount (i) (n)] do\n    if !(i < n) then\n      break\n    i := i + (1)\n    if i != 2 then\n      s := s + (i)",
        "bounded_step_before_ok",
        bl,
    );
    // A `break` binds to the innermost loop or `block`: one leaving a
    // `block` is skipped, since hiss writes the block's statements in line
    // where Lean's `break` would leave the loop around it. A plain scope
    // takes no `break`.
    check_skip(
        "fn f(c: bool) -> i64 { var x: i64 = 0; for i in 3 { x += 10; block { guard !c else { break; } x += 1; } } return x; }",
        "-- hiss: skipped f: unsupported break out of a block expression",
        "block_break_skip_ok",
    );
    check_emit(
        "fn f(c: bool) -> i64 { var x: i64 = 0; for i in 3 { x += 10; { guard !c else { break; } x += 1; } } return x; }",
        "    if !(!c) then\n      break\n    x := x + (1)",
        "scope_break_ok",
    );
}
