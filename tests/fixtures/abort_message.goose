// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: checked 8 0
// CHECK: pick 3
// CHECK: classify 10 20

// `abort(msg)` where it gives a value: at a function's end, in an `if` and
// in a `match`; Hiss.abort takes no message. Translated to
// lean/HissTests/Gen/AbortMessage.lean.

fn checked(n: i64) -> i64 {
    if n >= 0 { return n * 2; }
    abort("negative");
}

fn pick(n: i64) -> i64 {
    let v = if n > 0 { n } else { abort("not positive") };
    return v + 1;
}

fn classify(n: i64) -> i64 {
    return match n {
        0 => 10,
        1 => 20,
        _ => abort("other"),
    };
}

fn main() {
    print("checked ", checked(4), " ", checked(0));
    print("pick ", pick(2));
    print("classify ", classify(0), " ", classify(1));
}
