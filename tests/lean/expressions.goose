// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: tail_if_len_ok
// CHECK: tail_if_let_ok
// CHECK: tail_if_index_ok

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

fn check_emit(
    src:    const u8[:],
    needle: const u8[:],
    label:  const u8[:],
    opts:   const hiss::EmitOptions&,
) {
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

fn main() {
    let rel = hiss::default_emit_options();

    // The last statement of a body, an `if` whose branches end in the
    // function's value, is typed like any other statement.
    check_emit(
        "fn second(m: const u8[:]) -> u8 { return m[1]; } fn second_or_zero(m: const u8[:]) -> u8 { if m.len >= 2 { second(m) } else { 0 } }",
        "  if (Hiss.len m) >= 2 then\n    return (← second m)\n  else\n    return 0",
        "tail_if_len_ok",
        rel,
    );
    check_emit(
        "fn wraps(c: bool) -> bool { if c { var x = -1; x = x * 4611686018427387904; x * 4 == 0 } else { false } }",
        "    let mut x : Int64 := -1",
        "tail_if_let_ok",
        rel,
    );
    check_emit(
        "fn at(s: const u8[:], i: u32) -> u8 { if i < 3 { s[i] } else if s.len > 0 { s[0] } else { 0 } }",
        "    return (← Hiss.get s (Hiss.cast i : Int64))\n  else\n    if (Hiss.len s) > 0 then",
        "tail_if_index_ok",
        rel,
    );
}
