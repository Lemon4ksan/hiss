// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: tail_if_len_ok
// CHECK: tail_if_let_ok
// CHECK: tail_if_index_ok
// CHECK: unsigned_index_ok
// CHECK: unsigned_set_ok
// CHECK: unsigned_slice_ok
// CHECK: unsigned_count_ok
// CHECK: copy_ok
// CHECK: copy_stmt_ok
// CHECK: copy_named_id_ok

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
    // An index, a slice bound or a count of any integer type is an Int64
    // to Hiss; a u64 above i64.max is a negative one, out of bounds.
    check_emit(
        "fn hex_digit(v: u64) -> u8 { let digits = \"0123456789ABCDEF\"; let d = v & 15; return digits[d]; }",
        "  return (← Hiss.get digits (Hiss.cast d : Int64))",
        "unsigned_index_ok",
        rel,
    );
    check_emit(
        "fn put(b: u8[>..]&, i: u64, v: u8) { b[i] = v; }",
        "  b := (← Hiss.set b ((Hiss.cast i : Int64)) (v))",
        "unsigned_set_ok",
        rel,
    );
    check_emit(
        "fn mid(s: const u8[:], lo: u64, hi: u32) -> i64 { let t = s[lo..hi]; return t.len; }",
        "  let t := (← Hiss.slice s (Hiss.cast lo : Int64) (Hiss.cast hi : Int64))",
        "unsigned_slice_ok",
        rel,
    );
    check_emit(
        "fn trim(b: u8[>..]&, n: u64, k: u64) { b.resize(n); b.pop_n(k); }",
        "  b := (← Hiss.resizeShrink b ((Hiss.cast n : Int64)))\n  b := (← Hiss.popN b ((Hiss.cast k : Int64)))",
        "unsigned_count_ok",
        rel,
    );
    // `copy(x)` is the value x has: Lean values are never shared.
    check_emit(
        "struct P { a: i64 } fn f(s: const u8[:], p: P) -> i64 { var b: u8[>..] = []; b.append(s); let c = copy(b); var q = copy(p); q.a = 1; return c.len + q.a; }",
        "  let c := b\n  let mut q := p",
        "copy_ok",
        rel,
    );
    check_emit(
        "fn f(x: u8) -> i64 { copy(x); return copy(x); }",
        "  let _ := x\n  return (Hiss.cast x : Int64)",
        "copy_stmt_ok",
        rel,
    );
    check_emit(
        "struct P { a: i64 } fn f(id: const P&) -> P { return copy(id); }",
        "def f (id : P) : P := Id.run do\n  return id",
        "copy_named_id_ok",
        rel,
    );
}
