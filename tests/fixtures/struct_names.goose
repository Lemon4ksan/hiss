// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: both 7

// Two structs of one name in two namespaces, renamed alike in their
// declarations and every use; translated to lean/HissTests/Gen/StructNames.lean.
namespace h;

struct Span { pos: i64, end: i64 }

struct m::Span { x: i64 }

struct Resp { body: Span, code: i64 }

fn body_len(r: const Resp&) -> i64 { return r.body.end - r.body.pos; }

fn mx(s: m::Span) -> i64 { return s.x; }

fn both() -> i64 {
    let r = Resp { body: Span { pos: 2, end: 5 }, code: 200 };
    let d = default<m::Span>();
    return body_len(r) + mx(m::Span { x: 4 }) + d.x;
}

fn ::main() { print("both ", h::both()); }
