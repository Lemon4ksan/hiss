// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: operand_held_ok
// CHECK: operand_after_not_held_ok
// CHECK: operand_unwritten_not_held_ok
// CHECK: ref_arg_of_inner_call_not_held_ok
// CHECK: pop_operand_held_ok
// CHECK: by_value_arg_held_ok
// CHECK: slice_arg_not_held_ok
// CHECK: ref_arg_not_held_ok
// CHECK: struct_field_held_ok
// CHECK: result_held_ok
// CHECK: compound_old_held_ok
// CHECK: field_compound_old_held_ok
// CHECK: element_index_held_ok
// CHECK: mut_ref_call_arg_held_ok
// CHECK: call_stmt_arg_held_ok
// CHECK: print_arg_held_ok
// CHECK: growable_slice_arg_skip_ok
// CHECK: slice_expr_arg_skip_ok
// CHECK: growable_index_skip_ok
// CHECK: growable_element_dest_skip_ok
// CHECK: buf_method_recv_ok
// CHECK: fixed_index_ok
// CHECK: range_start_held_ok
// CHECK: range_start_end_held_ok
// CHECK: range_start_unwritten_ok
// CHECK: bounded_while_push_bound_ok
// CHECK: bounded_while_ref_bound_ok
// CHECK: bounded_while_field_bound_ok
// CHECK: bounded_while_ref_counter_ok

// Goose evaluates operands, arguments, fields and results left to right,
// and reads a by-value operand before the operands after it run
// (goose_spec.md §2, §7.3). hiss writes a call that writes a variable as
// statements before the one holding it, so an operand to its left that
// reads the variable is bound to a temporary first. A slice keeps the
// length its array had: one of a growable array, or a slice expression,
// before an operand that writes the array skips the function.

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
    var io = hiss::default_emit_options();
    io.allow_io = true;
    let bumpi = "fn bumpi(x: i64&) -> i64 { x = x + 1; return x; } ";
    let bump = "fn bump(b: u8[>..]&) -> i64 { b.push(7); return b.len; } ";
    let setx = "fn setx(s: i64[:]) -> i64 { s[0] = 50; return 0; } ";
    var src: u8[>..] = [];

    // An operand read before a call that writes its variable is bound first.
    src.clear(); src.append(bumpi); src.append("fn f() -> i64 { var a: i64 = 0; return a + bumpi(a); }");
    check_emit(src[..], "  let _h0 := a\n  let (_h2, _h1) := bumpi (a)\n  a := _h1\n  return ((_h0) + (_h2))", "operand_held_ok", rel);
    // Not one read after it, nor a variable the call leaves alone.
    src.clear(); src.append(bumpi); src.append("fn f() -> i64 { var a: i64 = 5; return bumpi(a) + a; }");
    check_lacks(src[..], "let _h0 := a", "operand_after_not_held_ok", rel);
    src.clear(); src.append(bumpi); src.append("fn f(b: i64) -> i64 { var a: i64 = 5; return b + bumpi(a); }");
    check_lacks(src[..], "let _h0 := b", "operand_unwritten_not_held_ok", rel);
    // The variable a call on the left takes by reference is no read of it.
    src.clear(); src.append(bumpi); src.append("fn f() -> i64 { var a: i64 = 5; return bumpi(a) * 2 + bumpi(a); }");
    check_emit(src[..], "  return ((((_h1) * (2))) + (_h3))", "ref_arg_of_inner_call_not_held_ok", rel);
    // `xs.pop()` writes `xs` too.
    check_emit(
        "fn f() -> i64 { var xs: i64[>..] = []; xs.push(1); return xs.len * 10 + xs.pop(); }",
        "  let _h0 := (Hiss.len xs) * 10\n  let _h1 ← Hiss.get (xs) ((Hiss.len (xs)) - 1)\n  xs := (← Hiss.pop xs)",
        "pop_operand_held_ok",
        rel,
    );

    // A by-value argument is a copy taken in turn.
    src.clear(); src.append(bumpi); src.append("fn sum2(x: i64, y: i64) -> i64 { return x * 10 + y; } fn f() -> i64 { var a: i64 = 0; return sum2(a, bumpi(a)); }");
    check_emit(src[..], "  let _h0 := a\n  let (_h2, _h1) := bumpi (a)\n  a := _h1\n  return (sum2 (_h0) (_h2))", "by_value_arg_held_ok", rel);
    // A slice or a reference is read where the callee reads it, after the
    // later arguments ran, as Goose reads it.
    src.clear(); src.append(setx); src.append("fn g(x: const i64[:], n: i64) -> i64 { return x[0] + n; } fn f() -> i64 { var xs: i64[2] = [1, 2]; return g(xs, setx(xs)); }");
    check_emit(src[..], "  let (_h1, _h0) ← setx (xs)\n  xs := _h0\n  let _h2 ← g (xs) (_h1)", "slice_arg_not_held_ok", rel);
    src.clear(); src.append(bumpi); src.append("fn gref(x: i64&, n: i64) -> i64 { return x * 10 + n; } fn f() -> i64 { var a: i64 = 0; return gref(a, bumpi(a)); }");
    check_lacks(src[..], "let _h0 := a", "ref_arg_not_held_ok", rel);
    // Fields and results.
    src.clear(); src.append(bumpi); src.append("struct P { x: i64, y: i64 } fn f() -> i64 { var a: i64 = 0; let p = P { x: a, y: bumpi(a) }; return p.y; }");
    check_emit(src[..], "  let p := ({ x := _h0, y := _h2 } : P)", "struct_field_held_ok", rel);
    src.clear(); src.append(bump); src.append("fn f() -> i64, i64 { var b: u8[>..] = []; return b.len, bump(b); }");
    check_emit(src[..], "  let _h0 := Hiss.len b\n  let (_h2, _h1) := bump (b)\n  b := _h1\n  return (_h0, _h2)", "result_held_ok", rel);

    // A compound assignment reads its old value first; an element
    // assignment resolves its index first.
    src.clear(); src.append(bumpi); src.append("fn f() -> i64 { var c: i64 = 0; c += bumpi(c); return c; }");
    check_emit(src[..], "  let _h0 := c\n  let (_h2, _h1) := bumpi (c)\n  c := _h1\n  c := _h0 + (_h2)", "compound_old_held_ok", rel);
    check_emit(
        "struct P { x: i64, y: i64 } fn bp(q: P&) -> i64 { q.x = q.x + 10; return 1; } fn f() -> i64 { var p = P { x: 1, y: 2 }; p.x += bp(p); return p.x; }",
        "  let _h0 := p.x\n  let (_h2, _h1) := bp (p)\n  p := _h1\n  p := { p with x := _h0 + (_h2) }",
        "field_compound_old_held_ok",
        rel,
    );
    src.clear(); src.append(bumpi); src.append("fn f() -> i64 { var xs: i64[3] = [10, 20, 30]; var i: i64 = 0; xs[i] = bumpi(i); return xs[0]; }");
    check_emit(src[..], "  let _h0 := i\n  let (_h2, _h1) := bumpi (i)\n  i := _h1\n  xs := (← Hiss.set xs (_h0) (_h2))", "element_index_held_ok", rel);

    // Arguments of calls written as statements.
    src.clear(); src.append(bumpi); src.append("fn put(v: i64, w: i64, out: u8[>..]&) { out.push((v + w) as u8); } fn f(out: u8[>..]&) { var a: i64 = 0; put(a, bumpi(a), out); }");
    check_emit(src[..], "  let _h1 := a\n  let (_h3, _h2) := bumpi (a)\n  a := _h2\n  let _h0 := put _h1 (_h3) out", "mut_ref_call_arg_held_ok", rel);
    src.clear(); src.append(bumpi); src.append("fn sink(x: i64, y: i64) -> i64 { return x + y; } fn f() { var a: i64 = 0; sink(a, bumpi(a)); }");
    check_emit(src[..], "  let _ := sink _h0 (_h2)", "call_stmt_arg_held_ok", rel);
    src.clear(); src.append(bumpi); src.append("fn main() { var a: i64 = 0; print(a, bumpi(a)); }");
    check_emit(src[..], "IO.println ((toString (_h0)) ++ (toString (_h2)))", "print_arg_held_ok", io);

    // A slice of a growable array keeps the length it had, which hiss does
    // not model; a slice expression is copied where Goose views it.
    src.clear(); src.append(bump); src.append("fn g(x: const u8[:], n: i64) -> i64 { return x.len + n; } fn f() -> i64 { var b: u8[>..] = []; return g(b, bump(b)); }");
    check_skip(src[..], "-- hiss: skipped f:", "view of an array before an operand that writes it: b (in f)", "growable_slice_arg_skip_ok");
    src.clear(); src.append(setx); src.append("fn g(x: const i64[:], n: i64) -> i64 { return x[0] + n; } fn f() -> i64 { var xs: i64[2] = [1, 2]; return g(xs[0..1], setx(xs)); }");
    check_skip(src[..], "-- hiss: skipped f:", "view of an array before an operand that writes it: xs (in f)", "slice_expr_arg_skip_ok");
    src.clear(); src.append(bump); src.append("fn f() -> u8 { var b: u8[>..] = []; b.push(1); return b[bump(b) - 1]; }");
    check_skip(src[..], "-- hiss: skipped f:", "view of an array before an operand that writes it: b (in f)", "growable_index_skip_ok");
    src.clear(); src.append(bump); src.append("fn f() -> i64 { var b: u8[>..] = []; b.push(1); b[0] = bump(b) as u8; return b.len; }");
    check_skip(src[..], "-- hiss: skipped f:", "view of an array before an operand that writes it: b (in f)", "growable_element_dest_skip_ok");
    // A buffer method's array is its destination, written last, and a
    // fixed array's length never changes: both translate.
    src.clear(); src.append(bump); src.append("fn f() -> i64 { var b: u8[>..] = []; b.push(bump(b) as u8); return b.len; }");
    check_emit(src[..], "  b := _h0\n  b := b.push ((Hiss.cast (_h1) : UInt8))", "buf_method_recv_ok", rel);
    src.clear(); src.append(setx); src.append("fn f() -> i64 { var xs: i64[2] = [1, 2]; return xs[setx(xs)]; }");
    check_emit(src[..], "  let _h2 ← Hiss.get (xs) (_h1)", "fixed_index_ok", rel);

    // A range's start is read once, before its end (goose_spec.md §6.5):
    // held where the body or the end writes what it reads, since hiss
    // reads it again in each iteration.
    check_emit(
        "fn f() -> i64 { var a: i64 = 0; var s: i64 = 0; for i in a..5 { a += 10; s += i; } return s; }",
        "  let _h0 := (a)\n  for _h1 in [0 : Hiss.rangeCount (_h0) (5)] do\n    let i : Int64 := (_h0) + Int64.ofNat _h1",
        "range_start_held_ok",
        rel,
    );
    src.clear(); src.append(bumpi); src.append("fn f() -> i64 { var a: i64 = 0; var n: i64 = 0; for i in a..bumpi(a) { n += 1; } return n; }");
    check_emit(src[..], "  let _h0 := (a)\n  let (_h2, _h1) := bumpi (a)", "range_start_end_held_ok", rel);
    check_lacks(
        "fn f(a: i64) -> i64 { var s: i64 = 0; for i in a..5 { s += i; } return s; }",
        "let _h0 := (a)",
        "range_start_unwritten_ok",
        rel,
    );
    // --bounded-loops reads a `while` bound once: not one the body writes,
    // through a buffer method, a mutable reference argument or a field, nor
    // a counter the body writes by reference.
    var bld = hiss::default_emit_options();
    bld.bounded_loops = true;
    check_lacks(
        "fn f() -> i64 { var xs: i64[>..] = []; xs.push(1); var i: i64 = 0; while i < xs.len { if xs.len < 5 { xs.push(2); } i += 1; } return i; }",
        "rangeCount",
        "bounded_while_push_bound_ok",
        bld,
    );
    src.clear(); src.append(bumpi); src.append("fn f() -> i64 { var n: i64 = 1; var i: i64 = 0; while i < n { if n < 5 { bumpi(n); } i += 1; } return i; }");
    check_lacks(src[..], "rangeCount", "bounded_while_ref_bound_ok", bld);
    check_lacks(
        "struct C { n: i64 } fn f() -> i64 { var c = C { n: 1 }; var i: i64 = 0; while i < c.n { if c.n < 5 { c.n += 1; } i += 1; } return i; }",
        "rangeCount",
        "bounded_while_field_bound_ok",
        bld,
    );
    check_lacks(
        "fn back(x: i64&) { x -= 2; } fn f(n: i64) -> i64 { var i: i64 = 0; var k: i64 = 0; while i < n { i += 1; if k < 3 { back(i); k += 1; } } return i; }",
        "rangeCount",
        "bounded_while_ref_counter_ok",
        bld,
    );
}
