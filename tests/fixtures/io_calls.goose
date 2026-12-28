// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: n = 3
// CHECK: n = 4
// CHECK: twice 14

// I/O through hiss lean --io (tools/lean_gen.py): callers of functions that
// print. Translated to lean/HissTests/Gen/IoCalls.lean;
// HissTests/IoCallsProps.lean runs it and compares what it prints with this
// program's output.

fn show(n: i64) -> i64 {
    print("n = ", n);
    return n * 2;
}

// Only calls a function that prints: IO too.
fn twice(n: i64) -> i64 {
    return show(n) + show(n + 1);
}

fn main() {
    print("twice ", twice(3));
}
