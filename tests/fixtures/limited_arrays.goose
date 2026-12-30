// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: built 2 1 1
// CHECK: assigned 2 2
// CHECK: passed 2 2 2
// CHECK: results 2 1
// CHECK: grown 2 2

// A limited array `T[..k]` built or assigned from an array of another kind
// takes its elements, and aborts past its capacity ("limited array capacity
// exceeded", goose_spec.md §4.2, §4.4, §5.3), as growing one does; hiss
// checks such a value with Hiss.toBounded. Translated to
// lean/HissTests/Gen/LimitedArrays.lean.

struct Rec { tag: u8[..2], n: i64 }

// Built: a `var`, a `let`, and a value that fits, which needs no check.
fn built(s: const u8[:]) -> i64 {
    var b: u8[..2] = s;
    return b.len;
}

fn built_let(s: const u8[:]) -> i64 {
    let b: u8[..2] = s;
    return b.len;
}

fn fits() -> i64 {
    var b: u8[..2] = [1];
    return b.len;
}

// Assigned: a variable, through a reference, a field.
fn assigned(s: const u8[:]) -> i64 {
    var b: u8[..2] = [];
    b = s;
    return b.len;
}

fn assign_through(b: u8[..2]&, s: const u8[:]) {
    b = s;
}

fn field_assigned(s: const u8[:]) -> i64 {
    var r = Rec { tag: [], n: 0 };
    r.tag = s;
    return r.tag.len;
}

// Passed by value, a field of a literal, a result.
fn take(b: u8[..2]) -> i64 { return b.len; }

fn passed(s: const u8[:]) -> i64 { return take(s); }

fn in_literal(s: const u8[:]) -> i64 {
    let r = Rec { tag: s, n: 1 };
    return r.tag.len + r.n;
}

fn result(s: const u8[:]) -> u8[..2] { return s; }

fn tail(s: const u8[:]) -> u8[..2] { s }

// Grown through a field, as through a variable.
fn field_grown(n: i64) -> i64 {
    var r = Rec { tag: [], n: 0 };
    for i in n { r.tag.push(i as u8); }
    return r.tag.len;
}

fn field_appended(s: const u8[:]) -> i64 {
    var r = Rec { tag: [], n: 0 };
    r.tag.append(s);
    return r.tag.len;
}

fn main() {
    print("built ", built("ab"), " ", built_let("a"), " ", fits());
    var b: u8[..2] = [];
    assign_through(b, "ab");
    print("assigned ", assigned("ab"), " ", b.len);
    print("passed ", passed("ab"), " ", in_literal("a"), " ", field_assigned("ab"));
    let r = result("ab");
    let t = tail("a");
    print("results ", r.len, " ", t.len);
    print("grown ", field_grown(2), " ", field_appended("ab"));
}
