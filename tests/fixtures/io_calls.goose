// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: n = 3, ok = true, c = 97
// CHECK: 3!
// CHECK: n = 4, ok = true, c = 97
// CHECK: 4!
// CHECK: <14> true -5 200

// I/O through hiss lean --io (tools/lean_gen.py): print, format, str and
// exit, and callers of functions that print. Translated to
// lean/HissTests/Gen/IoCalls.lean; HissTests/IoCallsProps.lean runs it and
// compares what it prints with this program's output.

fn show(n: i64) -> i64 {
    var out: u8[>..] = [];
    format(out, "n = ", n, ", ok = ", n > 0, ", c = ", 'a');
    print(out);
    print(str(n, "!"), " ", str());
    if n < 0 { exit(2); }
    return n * 2;
}

// Only calls a function that prints: IO too.
fn twice(n: i64) -> i64 {
    return show(n) + show(n + 1);
}

fn label(b: u8[>..]&, v: i64) {
    format(b, "<", v, ">");
}

fn main() {
    let t = twice(3);
    var b: u8[>..] = [];
    label(b, t);
    let u: u8 = 200;
    print(b, " ", true, " ", -5, " ", u);
}
