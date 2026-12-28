// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: tail_if_len_ok
// CHECK: tail_if_let_ok
// CHECK: tail_if_index_ok
// CHECK: if_return_operand_skip_ok
// CHECK: if_return_literal_skip_ok
// CHECK: if_return_value_ok
// CHECK: move_from_slice_skip_ok
// CHECK: block_value_skip_ok
// CHECK: block_value_single_ok
// CHECK: unsigned_index_ok
// CHECK: unsigned_set_ok
// CHECK: unsigned_slice_ok
// CHECK: unsigned_count_ok
// CHECK: copy_ok
// CHECK: copy_stmt_ok
// CHECK: copy_named_id_ok
// CHECK: for_array_literal_ok
// CHECK: let_array_literal_ok
// CHECK: array_const_strings_ok
// CHECK: array_const_structs_ok
// CHECK: array_const_u64_ok
// CHECK: append_array_literal_ok
// CHECK: struct_lit_if_lowered_ok
// CHECK: nested_lit_if_lowered_ok
// CHECK: array_lit_if_lowered_ok
// CHECK: positional_lit_if_lowered_ok
// CHECK: rest_lit_if_lowered_ok
// CHECK: variant_lit_if_lowered_ok
// CHECK: int_float_div_ok
// CHECK: float_to_int_ok
// CHECK: float_to_int_debug_ok
// CHECK: int_to_float_debug_ok
// CHECK: float_cast_ok
// CHECK: float_literal_f32_ok
// CHECK: float_global_f32_ok
// CHECK: float_mod_ok
// CHECK: named_const_u8_ok
// CHECK: named_const_neg_ok
// CHECK: named_const_i64_ok
// CHECK: named_const_pattern_ok
// CHECK: named_const_neg_pattern_ok
// CHECK: named_const_float_ok
// CHECK: named_const_default_ok
// CHECK: overload_float_args_ok
// CHECK: overload_int_args_ok
// CHECK: overload_result_widened_ok
// CHECK: overload_literal_arg_ok
// CHECK: overload_float_literal_ok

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
    var dbg = hiss::default_emit_options();
    dbg.debug_mode = true;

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
    // An `if` with a branch that returns, used as an operand or in a literal,
    // is skipped: lowered, the return would be taken for the `if`'s value.
    // As a `let` initializer or a whole returned value it is translated.
    check_skip(
        "fn g(s: const u8[:], ok: bool) -> u8 { return 1 + (if ok { return 9; } else { s[0] }); }",
        "-- hiss: skipped g: unsupported return inside an if expression",
        "return inside an if expression",
        "if_return_operand_skip_ok",
    );
    check_skip(
        "struct Out { n: i64, b: u8 } fn f(s: const u8[:], ok: bool) -> u8 { let o = Out { n: 1, b: if ok { return 9; } else { s[0] } }; return o.b; }",
        "-- hiss: skipped f: unsupported return inside an if expression",
        "return inside an if expression",
        "if_return_literal_skip_ok",
    );
    check_emit(
        "fn r(s: const u8[:], ok: bool) -> u8 { return if ok { return 9; } else { s[0] }; }",
        "  let _h0 ← if ok then do\n    pure (9)\n  else do",
        "if_return_value_ok",
        rel,
    );
    // Two constructs hiss cannot write, which a typed array literal reaches:
    // `move_from` into a slice (the copy would have to reach the array it
    // views) and a block with statements used as a value.
    check_skip(
        "fn f() -> i64 { var a = [1, 2]; a[..].move_from(a[..1]); return a[1]; }",
        "-- hiss: skipped f: unsupported move_from into a slice",
        "move_from into a slice",
        "move_from_slice_skip_ok",
    );
    check_skip(
        "fn d(s: const u8[:]) -> u8 { var n: i64 = 0; return s[{ n++; 1 }]; }",
        "-- hiss: skipped d: unsupported block with statements as a value",
        "block with statements as a value",
        "block_value_skip_ok",
    );
    check_emit(
        "fn e(k: i64) -> i64 { return { k + 1 }; }",
        "  return k + 1",
        "block_value_single_ok",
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
        "def f (id' : P) : P := Id.run do\n  return id'",
        "copy_named_id_ok",
        rel,
    );
    // An array literal no destination types is an array of its elements'
    // type, i64 for untyped integer constants, written where Lean would
    // make Nat of it.
    check_emit(
        "fn first_even() -> i64 { for a in [3, 5, 8, 9] { if a % 2 == 0 { return a; } } return -1; }",
        "  for a in (#[3, 5, 8, 9] : Array Int64) do\n    if (← Hiss.emod a 2) == 0 then",
        "for_array_literal_ok",
        rel,
    );
    check_emit(
        "fn sum3() -> i64 { let xs = [1, -2, 3]; var s: i64 = 0; for x in xs { s += x; } return s; }",
        "  let xs := (#[1, -2, 3] : Array Int64)",
        "let_array_literal_ok",
        rel,
    );
    check_emit(
        "let NAMES = [\"from\", \"to\"]; fn count_known(s: const u8[:]) -> i64 { var n: i64 = 0; for name in NAMES { if name == s { n++; } } return n; }",
        "def NAMES : Array (Array UInt8) := #[(#[102, 114, 111, 109] : Array UInt8), (#[116, 111] : Array UInt8)]",
        "array_const_strings_ok",
        rel,
    );
    check_emit(
        "struct P { a: i64 } let PTS = [P { a: 1 }, P { a: 2 }]; fn total() -> i64 { var t: i64 = 0; for p in PTS { t += p.a; } return t; }",
        "  deriving DecidableEq, Repr, Inhabited\n\ndef PTS : Array P := #[({ a := 1 } : P), ({ a := 2 } : P)]",
        "array_const_structs_ok",
        rel,
    );
    check_emit(
        "let WIDE = [18446744073709551615, 1]; fn total() -> u64 { var t: u64 = 0; for x in WIDE { t = t + x; } return t; }",
        "def WIDE : Array UInt64 := (#[18446744073709551615, 1] : Array UInt64)",
        "array_const_u64_ok",
        rel,
    );
    check_emit(
        "fn app(b: u8[>..]&) { b.append([7, 8]); }",
        "  b := b ++ (#[7, 8])",
        "append_array_literal_ok",
        rel,
    );
    // An aborting operand of an `if` inside a literal is lowered before the
    // literal, in field order, as it is elsewhere.
    check_emit(
        "struct Out { n: i64, b: u8 } fn pick(s: const u8[:], ok: bool) -> Out { return Out { n: 1, b: if ok { s[0] } else { 0 } }; }",
        "  let _h0 ← if ok then do\n    let _h1 ← Hiss.get (s) (0)\n    pure (_h1)\n  else do\n    pure (0)\n  return ({ n := 1, b := _h0 } : Out)",
        "struct_lit_if_lowered_ok",
        rel,
    );
    check_emit(
        "struct Out { n: i64, b: u8 } struct Wrap { o: Out, k: i64 } fn f(s: const u8[:], ok: bool) -> Wrap { return Wrap { o: Out { n: 1, b: if ok { s[0] } else { 0 } }, k: 2 }; }",
        "  return ({ o := ({ n := 1, b := _h0 } : Out), k := 2 } : Wrap)",
        "nested_lit_if_lowered_ok",
        rel,
    );
    check_emit(
        "fn f(s: const u8[:], ok: bool) -> u8 { let xs = [if ok { s[0] } else { 1 }, 2]; return xs[1]; }",
        "    pure (1)\n  let xs := #[_h0, 2]",
        "array_lit_if_lowered_ok",
        rel,
    );
    // The same in a positional literal (its values named after the fields),
    // a `..` literal (the fields left out at their defaults) and a variant
    // literal (its constructor): one field loop writes them, lowered or not.
    check_emit(
        "struct Out { n: i64, b: u8 } fn pick(s: const u8[:], ok: bool) -> Out { return Out { 1, if ok { s[0] } else { 0 } }; }",
        "    pure (0)\n  return ({ n := 1, b := _h0 } : Out)",
        "positional_lit_if_lowered_ok",
        rel,
    );
    check_emit(
        "struct R { a: u8, b: i64, c: bool } fn f(s: const u8[:], ok: bool) -> R { return R { a: if ok { s[0] } else { 9 }, .. }; }",
        "  return ({ a := _h0, b := 0, c := false } : R)",
        "rest_lit_if_lowered_ok",
        rel,
    );
    check_emit(
        "enum Shape { Circle { r: i64 }, Dot } fn f(s: const u8[:], ok: bool) -> Shape { return Shape.Circle { r: if ok { s[0] } else { 1 } }; }",
        "  return (Shape.Circle (r := _h0))",
        "variant_lit_if_lowered_ok",
        rel,
    );
    // An integer meeting a float converts to it; a float converts to an
    // integer by truncating and wrapping, checked by a debug `as`; float `/`
    // and `%` do not abort.
    check_emit(
        "fn ratio(n: i64) -> f64 { return 0.5 * ((n - 4) / 36.0); }",
        "def ratio (n : Int64) : Float := Id.run do\n  return 0.5 * ((Hiss.intToFloat (n - 4) : Float) / 36.0)",
        "int_float_div_ok",
        rel,
    );
    check_emit(
        "fn whole(f: f64) -> i64 { return f as! i64; } fn small(f: f32) -> u8 { return f as u8; }",
        "  return (Hiss.floatToInt (f : Float) : Int64)",
        "float_to_int_ok",
        rel,
    );
    check_emit(
        "fn small(f: f64) -> i32 { return f as i32; }",
        "def small (f : Float) : Res Int32 := do\n  return (← (Hiss.floatToIntChecked (f : Float) : Res Int32))",
        "float_to_int_debug_ok",
        dbg,
    );
    check_emit(
        "fn tof(n: i64) -> f32 { return n as f32; }",
        "def tof (n : Int64) : Float32 := Id.run do\n  return (Hiss.intToFloat n : Float32)",
        "int_to_float_debug_ok",
        dbg,
    );
    check_emit(
        "fn narrow(x: f64) -> f32 { return x as f32; } fn widen(x: f32) -> f64 { return x; } fn lit() -> f32 { return 0.1 as f32; }",
        "  return (Hiss.floatCast (x : Float) : Float32)\n\ndef widen (x : Float32) : Float := Id.run do\n  return (Hiss.floatCast x : Float)\n\ndef lit : Float32 := Id.run do\n  return (0.1 : Float32)",
        "float_cast_ok",
        rel,
    );
    check_emit(
        "fn half(n: i64) -> f32 { return n * 0.5; } fn mix(x: f32, n: i32) -> f32 { return x * 0.1 + n; }",
        "  return (Hiss.intToFloat n : Float32) * 0.5\n\ndef mix (x : Float32) (n : Int32) : Float32 := Id.run do\n  return (x * 0.1) + (Hiss.intToFloat n : Float32)",
        "float_literal_f32_ok",
        rel,
    );
    check_emit(
        "let K = 0.25; let H = 1.0 / 3.0; fn k(x: f32) -> f32 { return x * K; } fn h() -> f64 { return H * 3.0; }",
        "def K : Float := 0.25\n\ndef H : Float := 1.0 / 3.0\n\ndef k (x : Float32) : Float32 := Id.run do\n  return x * (Hiss.floatCast K : Float32)",
        "float_global_f32_ok",
        rel,
    );
    check_emit(
        "fn m(a: f64, b: f64) -> f64 { var t = a % b; t /= 2.0; t %= 0.75; return t; }",
        "def m (a : Float) (b : Float) : Float := Id.run do\n  let mut t := (Hiss.fmod a b)\n  t := t / (2.0)\n  t := Hiss.fmod t (0.75)",
        "float_mod_ok",
        rel,
    );
    // A named constant (no written type, an integer constant value) adapts
    // to the type of its use; at its own type it is written as it is.
    check_emit(
        "let SZ = 15; fn f(b: u8) -> u8 { return b + SZ; }",
        "  return b + (Hiss.cast SZ : UInt8)",
        "named_const_u8_ok",
        rel,
    );
    check_emit(
        "let NEG = -3; fn g(b: i32) -> i32 { return b + NEG; }",
        "  return b + (Hiss.cast NEG : Int32)",
        "named_const_neg_ok",
        rel,
    );
    check_emit(
        "let SZ = 15; fn h(n: i64) -> i64 { return n + SZ; }",
        "  return n + SZ\n",
        "named_const_i64_ok",
        rel,
    );
    check_emit(
        "let ALL = ~0; let F = 4; let NOT_F = ~F; fn k(x: u8) -> i64 { match x { ALL => 1, NOT_F => 2, _ => 0 } }",
        "  if (_h0 == (Hiss.cast ALL : UInt8)) then\n    return 1\n  else if (_h0 == (Hiss.cast NOT_F : UInt8)) then",
        "named_const_pattern_ok",
        rel,
    );
    check_emit(
        "let F = 4; let NOT_F = ~F; fn k(x: i8) -> i64 { match x { -NOT_F => 3, -8..-NOT_F => 4, _ => 0 } }",
        "  if (_h0 == (-(Hiss.cast NOT_F : Int8))) then\n    return 3\n  else if ((_h0 >= (-8)) && (_h0 < (-(Hiss.cast NOT_F : Int8)))) then",
        "named_const_neg_pattern_ok",
        rel,
    );
    check_emit(
        "let N = 3; fn m(x: f64) -> f64 { return x * N; }",
        "  return x * (Hiss.intToFloat N : Float)",
        "named_const_float_ok",
        rel,
    );
    check_emit(
        "let SZ = 15; struct D { len: u8 = SZ, n: i64 = 0 } fn get(d: D) -> u8 { return d.len; }",
        "  len : UInt8 := (Hiss.cast SZ : UInt8)",
        "named_const_default_ok",
        rel,
    );
    // A call to one of same-arity overloads is typed against the overload
    // its arguments' types pick, as the plan is: an f32 argument of an
    // f64/f32 pair stays f32, an i32 one of an i64/i32 pair stays i32.
    check_emit(
        "fn half(x: f64) -> f64 { return x * 0.5; } fn half(x: f32) -> f32 { return x * 0.5; } fn h32(a: f32) -> f32 { return half(a); } fn h64(b: f64) -> f64 { return half(b); }",
        "def h32 (a : Float32) : Float32 := Id.run do\n  return half__f32 a\n\ndef h64 (b : Float) : Float := Id.run do\n  return half__f64 b",
        "overload_float_args_ok",
        rel,
    );
    check_emit(
        "fn twice(x: i64) -> i64 { return x * 2; } fn twice(x: i32) -> i32 { return x * 2; } fn t32(a: i32) -> i32 { return twice(a); } fn t64(b: i64) -> i64 { return twice(b); }",
        "def t32 (a : Int32) : Int32 := Id.run do\n  return twice__i32 a\n\ndef t64 (b : Int64) : Int64 := Id.run do\n  return twice__i64 b",
        "overload_int_args_ok",
        rel,
    );
    check_emit(
        "fn twice(x: i64) -> i64 { return x * 2; } fn twice(x: i32) -> i32 { return x * 2; } fn both(a: i32, b: i64) -> i64 { return twice(a) + twice(b); }",
        "  return (Hiss.cast (twice__i32 a) : Int64) + (twice__i64 b)",
        "overload_result_widened_ok",
        rel,
    );
    check_emit(
        "fn half(x: f64) -> f64 { return x * 0.5; } fn half(x: f32) -> f32 { return x * 0.5; } fn q(a: f32) -> f32 { return half(a * 0.5); }",
        "  return half__f32 (a * 0.5)",
        "overload_literal_arg_ok",
        rel,
    );
    check_emit(
        "fn tag(x: f32) -> i64 { return 32; } fn tag(x: f64) -> i64 { return 64; } fn lit_tag() -> i64 { return tag(0.5); }",
        "def lit_tag : Int64 := Id.run do\n  return tag__f64 0.5",
        "overload_float_literal_ok",
        rel,
    );
}
