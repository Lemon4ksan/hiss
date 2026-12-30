// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: operands 1 12 12 12 2 22 7
// CHECK: arguments 1 5 500 1 1
// CHECK: results 1 2 0 1
// CHECK: assignments 1 2099 301 34
// CHECK: conditions 2 5 10 true
// CHECK: loops 10 41 10

// Goose evaluates operands, arguments, fields and results left to right,
// and reads a by-value operand before the operands after it run
// (goose_spec.md §2, §7.3); hiss writes a call that writes a variable
// before the statement holding it, so such an operand is bound to a
// temporary first. Translated to lean/HissTests/Gen/EvaluationOrder.lean.

import std;

struct P { x: i64, y: i64 }

fn bumpi(x: i64&) -> i64 {
    x = x + 1;
    return x;
}

fn bump(b: u8[>..]&) -> i64 {
    b.push(7);
    return b.len;
}

fn bumpp(q: P&) -> i64 {
    q.x = q.x + 10;
    q.y = 99;
    return 1;
}

fn sum2(x: i64, y: i64) -> i64 { return x * 10 + y; }
fn id(x: i64) -> i64 { return x; }

fn setx(s: i64[:]) -> i64 {
    s[0] = 50;
    return 0;
}

fn first_by(x: const i64[:], n: i64) -> i64 { return x[0] * 10 + n; }

// Operands: the left one is read before the call on the right runs.
fn left_operand() -> i64 {
    var a: i64 = 0;
    return a + bumpi(a);
}

fn right_operand() -> i64 {
    var a: i64 = 5;
    return bumpi(a) + a;
}

fn two_calls() -> i64 {
    var d: i64 = 0;
    return bumpi(d) * 10 + bumpi(d);
}

fn len_operand() -> i64 {
    var b: u8[>..] = [];
    b.push(1);
    return b.len * 10 + bump(b);
}

fn field_operand() -> i64 {
    var p = P { x: 1, y: 2 };
    return p.x + bumpp(p);
}

fn pop_operand() -> i64 {
    var xs: i64[>..] = [];
    xs.push(1);
    xs.push(2);
    return xs.len * 10 + xs.pop();
}

fn call_operand() -> i64 {
    var a: i64 = 3;
    return id(a) + bumpi(a);
}

// Arguments, fields and elements: a by-value one is a copy taken in turn;
// a slice sees what a later argument writes into its array.
fn by_value_arg() -> i64 {
    var a: i64 = 0;
    return sum2(a, bumpi(a));
}

fn builtin_arg() -> i64 {
    var a: i64 = 5;
    return min(a, bumpi(a));
}

fn slice_arg() -> i64 {
    var xs: i64[2] = [1, 2];
    return first_by(xs, setx(xs));
}

fn struct_fields() -> i64 {
    var a: i64 = 0;
    let p = P { x: a, y: bumpi(a) };
    return p.x * 10 + p.y;
}

fn array_elems() -> i64 {
    var a: i64 = 0;
    let xs: i64[2] = [a, bumpi(a)];
    return xs[0] * 10 + xs[1];
}

// A later result does not change an earlier one.
fn results() -> i64, i64 {
    var b: u8[>..] = [];
    b.push(1);
    return b.len, bump(b);
}

fn scalar_results() -> i64, i64 {
    var a: i64 = 0;
    return a, bumpi(a);
}

// Assignments: the destination first, a compound one's old value before
// the right-hand side.
fn compound() -> i64 {
    var c: i64 = 0;
    c += bumpi(c);
    return c;
}

fn field_compound() -> i64 {
    var p = P { x: 1, y: 2 };
    p.x += bumpp(p);
    return p.x * 1000 + p.y;
}

fn element_dest() -> i64 {
    var xs: i64[3] = [10, 20, 30];
    var i:  i64    = 0;
    xs[i] = bumpi(i);
    return xs[0] * 100 + xs[1] * 10 + i;
}

fn self_assign() -> i64 {
    var c: i64 = 3;
    c = c * 10 + bumpi(c);
    return c;
}

// Conditions.
fn if_cond() -> i64 {
    var a: i64 = 0;
    if a == bumpi(a) { return 1; }
    return 2;
}

fn while_cond() -> i64 {
    var a: i64 = 0;
    var n: i64 = 0;
    while a < bumpi(a) && n < 5 { n += 1; }
    return n;
}

fn match_scrut() -> i64 {
    var a: i64 = 0;
    match a + bumpi(a) {
        1 => { return 10; },
        _ => { return 20; },
    }
}

fn and_left() -> bool {
    var a: i64 = 0;
    return a + bumpi(a) == 1 && a == 1;
}

// A range's start is read once, before its end (goose_spec.md §6.5).
fn range_start() -> i64 {
    var a: i64 = 0;
    var s: i64 = 0;
    for i in a..5 {
        a += 10;
        s += i;
    }
    return s;
}

fn range_start_call() -> i64 {
    var a: i64 = 0;
    var n: i64 = 0;
    for i in a..bumpi(a) + 3 { n += 1; }
    return n * 10 + a;
}

fn range_start_u64() -> u64 {
    var a: u64 = 0;
    var s: u64 = 0;
    for i in a..5 {
        a += 10;
        s += i;
    }
    return s;
}

fn main() {
    print("operands ", left_operand(), " ", right_operand(), " ", two_calls(), " ", len_operand(), " ", field_operand(), " ", pop_operand(), " ", call_operand());
    print("arguments ", by_value_arg(), " ", builtin_arg(), " ", slice_arg(), " ", struct_fields(), " ", array_elems());
    let r1, r2 = results();
    let s1, s2 = scalar_results();
    print("results ", r1, " ", r2, " ", s1, " ", s2);
    print("assignments ", compound(), " ", field_compound(), " ", element_dest(), " ", self_assign());
    print("conditions ", if_cond(), " ", while_cond(), " ", match_scrut(), " ", and_left());
    print("loops ", range_start(), " ", range_start_call(), " ", range_start_u64());
}
