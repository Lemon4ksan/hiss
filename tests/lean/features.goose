// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: widen_ok
// CHECK: struct_enum_ok
// CHECK: const_ok
// CHECK: for_ok
// CHECK: sc_ok
// CHECK: slice_ref_ok
// CHECK: buf_ok
// CHECK: debug_add_ok
// CHECK: debug_cast_ok
// CHECK: filter_ok
// CHECK: call_sc_arg_ok
// CHECK: minmax_ok
// CHECK: bits_ok
// CHECK: slice_ok
// CHECK: for_elem_idx_ok
// CHECK: match_expr_ok
// CHECK: match_stmt_ok
// CHECK: mut_ref_if_ok
// CHECK: multi_assign_ok
// CHECK: ns_strip_ok
// CHECK: rec_kw_ok
// CHECK: res_array_ok
// CHECK: bool_rel_ok
// CHECK: const_order_ok
// CHECK: tilde_zero_ok
// CHECK: multi_ret_mut_ok
// CHECK: match_comma_char_ok
// CHECK: ret_byte_slice_ok
// CHECK: ret_byte_slice_pos_ok
// CHECK: slice_scalar_ok
// CHECK: slice_struct_ok
// CHECK: field_assign_local_ok
// CHECK: field_assign_ctrl_ok
// CHECK: field_assign_debug_ok
// CHECK: struct_mut_ref_ok
// CHECK: struct_mut_ref_discard_multi_ok
// CHECK: field_assign_mut_ref_rhs_ok
// CHECK: enum_match_native_ok
// CHECK: str_eq_ok
// CHECK: bounded_buf_ok
// CHECK: buf_pop_clear_ok
// CHECK: ret_byte_slice_tail_ok
// CHECK: const_struct_ref_ok
// CHECK: bounded_while_ok
// CHECK: kw_prefix_meta_ok
// CHECK: from_ident_binop_ok
// CHECK: for_ref_binder_ok
// CHECK: var_mut_ref_rebind_ok
// CHECK: lit_match_native_ok
// CHECK: mut_struct_slice_field_ok
// CHECK: mut_slice_index_write_ok
// CHECK: buf_index_write_ok
// CHECK: buf_resize_ok
// CHECK: const_array_lut_ok
// CHECK: const_enum_array_order_ok
// CHECK: const_str_array_ok
// CHECK: gen_buf_fn_ok
// CHECK: read_u64le_ok
// CHECK: read_u64le_first_let_ok
// CHECK: read_u64le_first_arg_ok
// CHECK: read_u64le_both_ok
// CHECK: mulhi_u64_extern_ok
// CHECK: defer_rollback_ok
// CHECK: overload_arity_ok
// CHECK: if_expr_return_ok
// CHECK: default_array_expr_ok
// CHECK: array_expr_elem_ok
// CHECK: repeat_array_lit_ok
// CHECK: kw_matches_ok
// CHECK: defer_block_ok
// CHECK: minmax_generic_ok
// CHECK: repeat_struct_field_ok
// CHECK: ns_alias_resolve_ok
// CHECK: ns_alias_keeps_decl_ns_ok
// CHECK: ct_barrier_extern_ok
// CHECK: let_bool_cmp_ok
// CHECK: bool_array_lut_ok
// CHECK: const_struct_array_lut_ok
// CHECK: neg_slice_bound_ok
// CHECK: tail_match_ok
// CHECK: write_le_u16_ok
// CHECK: struct_default_repeat_ok
// CHECK: minmax_plain_ok
// CHECK: resize_fill_ok
// CHECK: block_defer_ok
// CHECK: float_emit_ok
// CHECK: rec_terminating_ok
// CHECK: nested_slice_ok
// CHECK: slice_ret_safe_ok
// CHECK: mut_ref_call_widen_ok
// CHECK: overload_types_ok
// CHECK: cast_literal_operand_ok
// CHECK: big_array_chunks_ok
// CHECK: mangle_underscore_distinct_ok
// CHECK: mangle_array_tags_ok
// CHECK: mangle_fixed_len_ok
// CHECK: mut_ref_self_assign_ok
// CHECK: mut_ref_var_widen_ok
// CHECK: mut_ref_discard_widen_ok
// CHECK: cast_block_expr_lit_ok
// CHECK: cast_if_lit_ok
// CHECK: cast_tilde_shift_lit_ok
// CHECK: cast_neg_bin_lit_ok
// CHECK: cast_debug_lit_ok
// CHECK: chunk_kw_name_ok
// CHECK: chunk_512_exact_ok
// CHECK: chunk_513_ok
// CHECK: kw_struct_type_ok
// CHECK: kw_enum_type_ok
// CHECK: bounded_append_checked_ok
// CHECK: untyped_neg_let_ok
// CHECK: untyped_expr_let_ok
// CHECK: untyped_u64_let_ok
// CHECK: untyped_if_return_let_ok
// CHECK: neg_named_const_ok
// CHECK: shift_named_const_ok
// CHECK: u64_named_const_ok
// CHECK: match_qual_const_ok
// CHECK: match_qual_list_ok
// CHECK: match_neg_qual_const_ok
// CHECK: match_neg_qual_range_ok
// CHECK: match_pat_const_decl_ok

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
    var dbg = hiss::default_emit_options();
    dbg.debug_mode = true;
    var flt = hiss::default_emit_options();
    for b in "outer" {
        flt.fn_filter.push(b);
    }

    check_emit(
        "fn hex(b: u8) -> u32 { return b - '0'; }",
        "return (Hiss.cast (b - 48) : UInt32)",
        "widen_ok",
        rel,
    );
    check_emit(
        "enum E { A, B } struct S { x: u16 = 0, } fn mk(e: E) -> S { if e == E.A { return S { x: 1 }; } return S { x: 2 }; }",
        "inductive E where",
        "struct_enum_ok",
        rel,
    );
    check_emit(
        "const K: u32 = 42; fn get_k() -> u32 { return K; }",
        "def K : UInt32 := 42",
        "const_ok",
        rel,
    );
    check_emit(
        "fn sum_n(n: u32) -> i64 { var s: i64 = 0; for i in 0..n { s += i; } return s; }",
        "Hiss.rangeCount (0) (Hiss.cast (n) : Int64)",
        "for_ok",
        rel,
    );
    check_emit(
        "fn gd(a: i32, b: i32) -> bool { return b != 0 && (a / b) > 1; }",
        "Hiss.div (a) (b)",
        "sc_ok",
        rel,
    );
    check_emit(
        "fn rd(s: const u8[:], pos: i64&) -> u8, bool { guard pos >= 0 && pos < s.len else { return 0, false; } let b = s[pos]; pos += 1; return b, true; }",
        "Res (UInt8 × Bool × Int64) := do",
        "slice_ref_ok",
        rel,
    );
    check_emit(
        "fn push1(out: u8[>..]&, b: u8) { out.push(b); }",
        "out := out.push (b)",
        "buf_ok",
        rel,
    );
    check_emit(
        "fn add(a: i32, b: i32) -> i32 { return a + b; }",
        "(← Hiss.addChecked a b)",
        "debug_add_ok",
        dbg,
    );
    check_emit(
        "fn nar(x: i64) -> u8 { return x as u8; }",
        "Hiss.castChecked x : Res UInt8",
        "debug_cast_ok",
        dbg,
    );
    check_emit(
        "fn helper(x: i32) -> i32 { return x + 1; } fn outer(x: i32) -> i32 { return helper(x); } fn ignored(x: f32) -> f32 { return x; }",
        "def outer",
        "filter_ok",
        flt,
    );
    check_emit(
        "fn sink(c: bool) {} fn caller(a: i32, b: i32) { sink(b != 0 && (a / b) > 0); }",
        "let _h0 ← if",
        "call_sc_arg_ok",
        rel,
    );
    check_emit(
        "fn clamp_u8(x: u32) -> u8 { return min(max(x, 1), 255) as! u8; }",
        "Hiss.min (Hiss.max x 1) 255",
        "minmax_ok",
        rel,
    );
    check_emit(
        "fn lead(x: u32) -> i64 { return clz(x) + ctz(x) + popcount(x); }",
        "Hiss.clz (Hiss.cast x : UInt64)",
        "bits_ok",
        rel,
    );
    check_emit(
        "fn rd2(s: const u8[:], o: i64) -> u8 { let t = s[o..o + 2]; let _ = t[1..]; let __ = t[..1]; return t[0]; }",
        "Hiss.slice s o (o + 2)",
        "slice_ok",
        rel,
    );
    check_emit(
        "fn scan(s: const u8[:], lo: i64, hi: i64) -> i64 { var acc: i64 = 0; for b, i in s[lo..hi] { if b != 0 { acc += i; } } return acc; }",
        ".zipIdx do",
        "for_elem_idx_ok",
        rel,
    );
    check_emit(
        "const K1: u8 = 1; fn rank(x: u8) -> i32 { return match x { K1, 2 => 10, _ => x, }; }",
        "(x == K1) || (x == 2)",
        "match_expr_ok",
        rel,
    );
    check_emit(
        "enum Kind { A, B } fn code(k: Kind) -> u8 { match k { A => { return 1; }, B => { return 2; }, } }",
        "else\n    return 2",
        "match_stmt_ok",
        rel,
    );
    check_emit(
        "fn bump(s: u64&) -> u64 { s += 1; return s; } fn pick(seed: u64) -> u64 { var sm = seed; return if seed == 0 { bump(sm) } else { seed }; }",
        "sm := _h",
        "mut_ref_if_ok",
        rel,
    );
    check_emit(
        "fn pair() -> i32, bool { return 1, true; } fn use_pair() -> i32 { var a: i32 = 0; var b: bool = false; a, b = pair(); return if b { a } else { 0 }; }",
        "a := _h0",
        "multi_assign_ok",
        rel,
    );
    check_emit(
        "namespace pkg; enum Tag { X, Y } fn id(t: pkg::Tag) -> bool { return t == pkg::Tag.X; }",
        "(t : Tag)",
        "ns_strip_ok",
        rel,
    );
    check_emit(
        "fn kw(x: i32) -> i32 { let rec = x + 1; return rec; }",
        "let «rec» := x + 1",
        "rec_kw_ok",
        rel,
    );
    check_emit(
        "fn push_at(out: u8[>..]&, s: const u8[:], i: i64) { out.push(s[i]); }",
        "Res (Array UInt8) := do",
        "res_array_ok",
        rel,
    );
    check_emit(
        "fn chk(s: const u8[:], i: i64) -> bool { return i < s.len && s[i] <= 32; }",
        "decide ((_h1) <= (32))",
        "bool_rel_ok",
        rel,
    );
    check_emit(
        "const BASE: u32 = 1; const DERIVED: u32 = BASE | 2; struct Cfg { flags: u32 = DERIVED, } fn mk() -> Cfg { return Cfg { .. }; }",
        "def BASE : UInt32 := 1\n\ndef DERIVED : UInt32 := BASE ||| 2\n\nstructure Cfg",
        "const_order_ok",
        rel,
    );
    check_emit(
        "fn all_ones() -> u64 { return (~0 as u64); }",
        "~~~(0 : UInt64)",
        "tilde_zero_ok",
        rel,
    );
    check_emit(
        "fn step(c: i64&) -> u64, bool { c += 1; return 7, true; } fn wrap(c: i64&) -> u64, bool { return step(c); }",
        "let (_h1, _h2, _h0) := step (c)",
        "multi_ret_mut_ok",
        rel,
    );
    check_emit(
        "fn is_p(cp: u8) -> bool { return match cp { '.', ',', '\\'', '\\\\', '!' => true, _ => false, }; }",
        "(cp == 46) || (cp == 44) || (cp == 39) || (cp == 92) || (cp == 33)",
        "match_comma_char_ok",
        rel,
    );
    check_emit(
        "fn sub_bytes(data: const u8[:], lo: i64, hi: i64) -> const u8[:] { return data[lo..hi]; } fn head(data: const u8[:], lo: i64, hi: i64) -> u8 { let s = sub_bytes(data, lo, hi); return s[0]; }",
        "def sub_bytes (data : Array UInt8) (lo : Int64) (hi : Int64) : Res (Array UInt8) := do",
        "ret_byte_slice_ok",
        rel,
    );
    check_emit(
        "fn take_head(data: const u8[:], pos: i64&) -> const u8[:], bool { guard pos >= 0 && pos < data.len else { return data[..0], false; } let start = pos; pos += 1; return data[start..pos], true; }",
        "Res (Array UInt8 × Bool × Int64) := do",
        "ret_byte_slice_pos_ok",
        rel,
    );
    check_emit(
        "fn sum_i32(xs: const i32[:], lo: i64, hi: i64) -> i64 { var acc: i64 = xs[0]; for x in xs[lo..hi] { acc += x; } for x, i in xs { if x > 0 { acc += i; } } return acc + xs.len; }",
        "let x : Int32 := _h",
        "slice_scalar_ok",
        rel,
    );
    check_emit(
        "struct Item { k: u16 = 0, v: i32 = 0, } fn pick_v(items: const Item[:], idx: i64) -> i32 { for it, i in items { if i == idx { return it.v; } } return 0; }",
        "let it : Item := _h",
        "slice_struct_ok",
        rel,
    );
    check_emit(
        "struct S { a: i32 = 0, b: u16 = 0, } fn make(x: i32, y: u8) -> S { var s = S { .. }; s.a = x; s.b = y; s.a += 2; s.b++; return s; }",
        "s := { s with b := (Hiss.cast y : UInt16) }",
        "field_assign_local_ok",
        rel,
    );
    check_emit(
        "struct S { a: i32 = 0, ok: bool = false, } fn upd(s: S&, x: i32, y: i32, c: bool) { s.a = if c { x / y } else { 0 }; s.ok = y != 0 && (x / y) > 0; s.a /= y; }",
        "let _h",
        "field_assign_ctrl_ok",
        rel,
    );
    check_emit(
        "struct S { a: i32 = 0, } fn bump(s: S&, x: i32) { s.a += x; }",
        "← Hiss.addChecked s.a (x)",
        "field_assign_debug_ok",
        dbg,
    );
    check_emit(
        "struct S { a: i32 = 0, } fn bump(s: S&, d: i32) -> i32 { s.a += d; return s.a; } fn run(s: S&, c: bool) -> i32 { let r = if c { s.bump(1) } else { 0 }; return r + s.a; }",
        "def bump (s : S) (d : Int32) : Int32 × S := Id.run do",
        "struct_mut_ref_ok",
        rel,
    );
    check_emit(
        "struct S { a: i32 = 0, } fn step(s: S&) -> i32, bool { s.a += 1; return s.a, true; } fn caller(s: S&) { step(s); }",
        "let (_, _, _h0) := step s",
        "struct_mut_ref_discard_multi_ok",
        rel,
    );
    check_emit(
        "struct S { a: i32 = 0, } fn inc(v: i32&) -> i32 { v += 1; return v; } fn caller(s: S&, other: i32&) { s.a = inc(other); }",
        "other := _h0\n  s := { s with a := _h1 }",
        "field_assign_mut_ref_rhs_ok",
        rel,
    );
    check_emit(
        "enum E { A, B, C } fn idx(e: E) -> i64 { return match e { A => 0, B, C => 1, }; }",
        "(match e with\n  | E.A => 0\n  | E.B | E.C => 1)",
        "enum_match_native_ok",
        rel,
    );
    check_emit(
        "fn not_dot(s: const u8[:]) -> bool { return s != \".\" && s != \"..\"; }",
        "(#[46] : Array UInt8)",
        "str_eq_ok",
        rel,
    );
    check_emit(
        "fn mk_buf() -> i64 { var digits: u8[..24] = []; digits.push('0'); return digits.len; }",
        "let mut digits : Array UInt8 := (#[] : Array UInt8)",
        "bounded_buf_ok",
        rel,
    );
    check_emit(
        "fn trim_and_clr(out: u8[>..]&, flag: bool) { if flag { out.clear(); } else { out.pop(); } }",
        "out := (← Hiss.pop out)",
        "buf_pop_clear_ok",
        rel,
    );
    check_emit(
        "fn tail(s: const u8[:], k: i64) -> const u8[:] { return s[k..]; }",
        ": Res (Array UInt8) := do",
        "ret_byte_slice_tail_ok",
        rel,
    );
    check_emit(
        "struct Mem { len: u64 = 0, } fn ok(m: const Mem&, off: u64) -> bool { return off <= m.len; }",
        "def ok (m : Mem) (off : UInt64) : Bool",
        "const_struct_ref_ok",
        rel,
    );
    var bld = hiss::default_emit_options();
    bld.bounded_loops = true;
    check_emit(
        "fn scan_w(s: const u8[:]) -> bool { let n = s.len; var i: i64 = 0; while i < n { if s[i] >= 0x80 { return false; } i += 1; } return true; }",
        "in [0 : Hiss.rangeCount (i) (n)] do",
        "bounded_while_ok",
        bld,
    );
    check_emit(
        "fn kws(prefix: const u8[:]) -> u8 { var meta: u8 = 0; if prefix.len > 0 { meta = 1; } return meta; }",
        "let mut «meta» : UInt8 := 0",
        "kw_prefix_meta_ok",
        rel,
    );
    check_emit(
        "fn clamp_from(from: i64, n: i64) -> i64 { return if from < 0 { 0 } else if from > n { n } else { from }; }",
        "if «from» < 0 then 0",
        "from_ident_binop_ok",
        rel,
    );
    check_emit(
        "struct S { x: u32 = 0, } fn sum_s(xs: const S[:]) -> u32 { var s: u32 = 0; for &it, i in xs { if i >= 0 { s += it.x; } } for &it in xs { s += it.x; } return s; }",
        "let it : S := _h0.1",
        "for_ref_binder_ok",
        rel,
    );
    check_emit(
        "fn step(c: i64&) -> u64 { c += 1; return 7; } fn run(c: i64&) -> u64 { var x = step(c); if x > 0 { x = step(c); } return x; }",
        "let mut x := _h",
        "var_mut_ref_rebind_ok",
        rel,
    );
    check_emit(
        "fn tbl(x: u32) -> u32 { return match x { 1 => 10, 2 => 20, 3 => 30, 4 => 40, 5 => 50, 6 => 60, 7 => 70, 8 => 80, 9 => 90, 10 => 100, 11 => 110, 12 => 120, 13 => 130, 14 => 140, 15 => 150, 16 => 160, 17 => 170, _ => 0, }; }",
        "(match x with\n  | 1 => 10",
        "lit_match_native_ok",
        rel,
    );
    check_emit(
        "struct Buf { data: u8[:], len: i64 = 0, } fn put(b: Buf&, v: u8) { b.data[b.len] = v; b.len += 1; }",
        "Hiss.set b.data (b.len) (v)",
        "mut_struct_slice_field_ok",
        rel,
    );
    check_emit(
        "fn poke(dst: u8[:], i: i64, v: u8) { dst[i] = v; }",
        "dst := (← Hiss.set dst (i) (v))",
        "mut_slice_index_write_ok",
        rel,
    );
    check_emit(
        "fn poke_buf(out: u8[>..]&, i: i64, v: u8) { out[i] = v; }",
        "out := (← Hiss.set out (i) (v))",
        "buf_index_write_ok",
        rel,
    );
    check_emit(
        "fn trunc(out: u8[>..]&, n: i64) { out.resize(n); }",
        "out := (← Hiss.resizeShrink out (n))",
        "buf_resize_ok",
        rel,
    );
    check_emit(
        "const LUT: u16[3] = [1, 2, 3]; fn get_lut(i: i64) -> u16 { return LUT[i]; }",
        "def LUT : Array UInt16 := #[1, 2, 3]",
        "const_array_lut_ok",
        rel,
    );
    check_emit(
        "enum Op { A, B } const OPS: Op[2] = [Op.A, Op.B]; fn op_at(i: i64) -> Op { return OPS[i]; }",
        "inductive Op where\n  | A\n  | B\n  deriving DecidableEq, Repr, Inhabited\n\ndef OPS : Array Op := #[Op.A, Op.B]",
        "const_enum_array_order_ok",
        rel,
    );
    check_emit(
        "const NAMES: const u8[:][2] = [\"ab\", \"cd\"]; fn name_at(i: i64) -> const u8[:] { return NAMES[i]; }",
        "def NAMES : Array (Array UInt8) := #[(#[97, 98] : Array UInt8), (#[99, 100] : Array UInt8)]",
        "const_str_array_ok",
        rel,
    );
    check_emit(
        "fn emit_b<B>(v: u8, out: B&) { out.push(v); }",
        "def emit_b (v : UInt8) (out : Array UInt8) : Array UInt8 := Id.run do",
        "gen_buf_fn_ok",
        rel,
    );
    check_emit(
        "fn rd(src: const u8[:], pos: i64) -> u64, bool { return binary::read_u64le(src, pos); }",
        "Hiss.read_u64le src pos",
        "read_u64le_ok",
        rel,
    );
    // Where one value goes, a call gives its first result (goose_spec.md §7.1).
    check_emit(
        "fn rd(src: const u8[:]) -> u64 { let v = binary::read_u64le(src, 0); return v; }",
        "  let v := (Hiss.read_u64le src 0).1",
        "read_u64le_first_let_ok",
        rel,
    );
    check_emit(
        "fn id(v: u64) -> u64 { return v; } fn rd(src: const u8[:]) -> u64 { return id(binary::read_u64le(src, 0)) * 2; }",
        "  return (id' (Hiss.read_u64le src 0).1) * 2",
        "read_u64le_first_arg_ok",
        rel,
    );
    check_emit(
        "fn rd(src: const u8[:]) -> u64 { let v, ok = binary::read_u64le(src, 0); if !ok { return 0; } return v; }",
        "  let (v, ok) := Hiss.read_u64le src 0",
        "read_u64le_both_ok",
        rel,
    );
    check_emit(
        "extern fn mulhi_u64(a: u64, b: u64) -> u64 = \"gs_mulhi_u64\"; fn mul_w(a: u64, b: u64) -> u64, u64 { return a * b, mulhi_u64(a, b); }",
        "Hiss.mulhi_u64 a b",
        "mulhi_u64_extern_ok",
        rel,
    );
    check_emit(
        "fn take(c: i64&, flag: bool) -> bool { let saved = c; var ok = false; defer if !ok { c = saved; }; c += 1; if !flag { return false; } ok = true; return true; }",
        "if !ok then\n      c := saved",
        "defer_rollback_ok",
        rel,
    );
    check_emit(
        "fn ov(x: i32, y: i32) -> i32 { return x + y; } fn ov(x: i32) -> i32 { return ov(x, 1); }",
        "def ov_1 (x : Int32) : Int32 := Id.run do\n  return ov_2 x 1",
        "overload_arity_ok",
        rel,
    );
    check_emit(
        "fn bucket(b: u8) -> i64 { let k: i64 = if b == '-' { 26 } else if b >= 'a' && b <= 'z' { b - 'a' } else { return -1; }; return k; }",
        "let mut k : Int64 := default",
        "if_expr_return_ok",
        rel,
    );
    check_emit(
        "struct Rc { g_slot: u8[256] = default<u8[256]>(), } fn mk() -> Rc { return Rc { .. }; }",
        "g_slot : Array UInt8 := (Array.replicate 256 (default : UInt8))",
        "default_array_expr_ok",
        rel,
    );
    check_emit(
        "fn wr16<B>(out: B&, val: u16) { let bytes: u8[2] = [((val >> 8) & 0xFF) as u8, (val & 0xFF) as u8]; out.append(bytes[..]); }",
        "#[(Hiss.cast ((Hiss.shr val 8) &&& 0xFF) : UInt8), (Hiss.cast (val &&& 0xFF) : UInt8)]",
        "array_expr_elem_ok",
        rel,
    );
    check_emit(
        "struct Info { buf: u8[64] = [0; 64], } fn mk() -> Info { var digits: u8[12] = [0; 12]; return Info { .. }; }",
        "(Array.replicate 64 (0))",
        "repeat_array_lit_ok",
        rel,
    );
    check_emit(
        "fn chk(x: i32) -> bool { let matches = x == 1; return matches; }",
        "let «matches» := x == 1",
        "kw_matches_ok",
        rel,
    );
    check_emit(
        "fn sk(input: const u8[:], pos: i64&) -> i64 { var p = pos; defer { pos = p; } let n = input.len; p = n; return n - 1; }",
        "let n := Hiss.len input\n  p := n\n  let _h0 := n - 1\n  pos := p",
        "defer_block_ok",
        rel,
    );
    check_emit(
        "fn clamp_rev(period: i64, slen: i64) -> i64 { return max<i64>(0, min(period, slen)); }",
        "Hiss.max 0 (Hiss.min period slen)",
        "minmax_generic_ok",
        rel,
    );
    check_emit(
        "struct Entry { x: u16 = 0, } struct Tbl { es: Entry[4] = [Entry { x: 7, .. }; 4], } fn mk() -> Tbl { return Tbl { .. }; }",
        "(Array.replicate 4 (({ x := 7 } : Entry)))",
        "repeat_struct_field_ok",
        rel,
    );
    check_emit(
        "namespace wing_core; namespace core = wing_core; fn sub_sat_i64(a: i64, b: i64) -> i64 { if a < b { return 0; } return a - b; } fn apparent(resp: i64, dt: i64) -> i64 { return max(0, core::sub_sat_i64(resp, dt)); }",
        "Hiss.max 0 (sub_sat_i64 resp dt)",
        "ns_alias_resolve_ok",
        rel,
    );
    check_emit(
        "namespace wing_core; namespace core = wing_core; fn f(x: i64) -> i64 { return x; }",
        "namespace wing_core",
        "ns_alias_keeps_decl_ns_ok",
        rel,
    );
    check_emit(
        "extern fn ct_barrier_u64(val: u64) -> u64 = \"wing_ct_barrier_u64\"; fn ct_mask_u64(bit: u64) -> u64 { return ct_barrier_u64(0 - (bit & 1)); }",
        "id (0 - (bit &&& 1))",
        "ct_barrier_extern_ok",
        rel,
    );
    check_emit(
        "fn is_small(a: i64, b: i64) -> bool { var small = a < b; return small; }",
        "let mut small : Bool := a < b",
        "let_bool_cmp_ok",
        rel,
    );
    check_emit(
        "const LUT: bool[4] = [true, true, true, false]; fn lut_at(i: i64) -> bool { return LUT[i]; }",
        "#[true, true, true, false]",
        "bool_array_lut_ok",
        rel,
    );
    check_emit(
        "struct Row { name: const u8[:], val: const u8[:], } const TBL: Row[1] = [Row { name: \":a\", val: \"\" },]; fn tbl_at(i: i64) -> Row { return TBL[i]; }",
        "name := (#[58, 97] : Array UInt8)",
        "const_struct_array_lut_ok",
        rel,
    );
    check_emit(
        "fn tail_neg(val: const u8[:]) -> const u8[:] { return val[^1..]; }",
        "Hiss.slice val ((Hiss.len val) - 1) (Hiss.len val)",
        "neg_slice_bound_ok",
        rel,
    );
    check_emit(
        "fn dim(m: i32) -> i32 { match m { 2 => 28, 4, 6, 9, 11 => 30, _ => 31, } }",
        "return 28",
        "tail_match_ok",
        rel,
    );
    check_emit(
        "fn wr16(out: u8[>..]&, val: u16) { let bytes: u8[2] = [(val & 0xFF) as u8, ((val >> 8) & 0xFF) as u8]; out.append(bytes[..]); }",
        "#[(Hiss.cast (val &&& 0xFF) : UInt8)",
        "write_le_u16_ok",
        rel,
    );
    check_emit(
        "struct E { k: u32 = 0, } struct D { es: E[4] = [E { .. }; 4], buf: u8[8] = [0; 8], } fn mk_d() -> D { return D { .. }; }",
        "(Array.replicate 4 (",
        "struct_default_repeat_ok",
        rel,
    );
    check_emit(
        "fn mm(a: i64, b: i64) -> i64 { return max(0, min(a, b)); }",
        "Hiss.max 0 (Hiss.min a b)",
        "minmax_plain_ok",
        rel,
    );
    check_emit(
        "fn rfill(out: u8[>..]&, n: i64, v: u8) { out.resize(n, v); }",
        "Hiss.resizeFill out",
        "resize_fill_ok",
        rel,
    );
    check_emit(
        "fn bdef(c: i64&, flag: bool) -> i64 { if flag { let saved = c; defer { c = saved; }; c += 1; return c; } return c; }",
        "if flag then\n    let saved := c",
        "block_defer_ok",
        rel,
    );
    check_emit(
        "fn fadd(x: f64, y: f64) -> f64 { return x + y; }",
        "Float",
        "float_emit_ok",
        rel,
    );
    check_emit(
        "recursive fn fact(n: i32) -> i32 { if n <= 1 { return 1; } return n * fact(n - 1); }",
        "def fact (n : Int32) : Int32 := Id.run do\n  if n <= 1 then\n    return 1\n  return n * (fact (n - 1))\ntermination_by Hiss.trips 1 n\ndecreasing_by all_goals hiss_down\n",
        "rec_terminating_ok",
        rel,
    );
    check_emit(
        "fn f(s: const u8[:][:]) -> i64 { return s.len; }",
        "def f (s : Array (Array UInt8)) : Int64",
        "nested_slice_ok",
        rel,
    );
    check_emit(
        "fn f(out: u8[>..]&, s: const u8[:]) -> const u8[:] { out.push(0); return s; }",
        "return (s, out)",
        "slice_ret_safe_ok",
        rel,
    );
    check_emit(
        "fn get4(c: i64&) -> u32 { c += 4; return 7; } fn wide(c: i64&) -> u64 { let x: u64 = get4(c); return x; }",
        "let x := (Hiss.cast _h",
        "mut_ref_call_widen_ok",
        rel,
    );
    check_emit(
        "struct Tea { k: u32 = 0, } struct Xtea { k: u32 = 0, } fn bl(k: const Tea&) -> i64 { return 8; } fn bl(k: const Xtea&) -> i64 { return 16; } fn both(a: const Tea&, b: const Xtea&) -> i64 { return bl(a) + bl(b); }",
        "return (bl__Tea a) + (bl__Xtea b)",
        "overload_types_ok",
        rel,
    );
    check_emit(
        "fn m(k: i64) -> u8 { return (255 % (1 << k)) as! u8; }",
        "(Hiss.shl 1 k)) : Int64) : UInt8)",
        "cast_literal_operand_ok",
        rel,
    );
    var big: u8[>..] = [];
    big.append("let TBL: u32[300] = [");
    for i in 300 {
        big.append("7, ");
    }
    big.append("]; fn at(i: i64) -> u32 { return TBL[i]; }");
    check_emit(big[..], "def TBL : Array UInt32 := (#[TBL_c0, TBL_c1] : Array (Array UInt32)).flatten", "big_array_chunks_ok", rel);
    check_emit(
        "struct Foo_A { x: i64 = 0, } struct FooA { x: i64 = 0, } fn f(a: const Foo_A&) -> i64 { return a.x; } fn f(a: const FooA&) -> i64 { return a.x + 1; } fn go(a: const Foo_A&, b: const FooA&) -> i64 { return f(a) + f(b); }",
        "return (f__Foo_A a) + (f__FooA b)",
        "mangle_underscore_distinct_ok",
        rel,
    );
    check_emit(
        "fn g(x: const u8[:]) -> i64 { return x.len; } fn g(x: u8[16]) -> i64 { return x.len + 1; } fn both(a: const u8[:], b: u8[16]) -> i64 { return g(a) + g(b); }",
        "return (g__u8_sl a) + (g__u8_a16 b)",
        "mangle_array_tags_ok",
        rel,
    );
    check_emit(
        "fn h(x: u8[16]) -> i64 { return 16; } fn h(x: u8[32]) -> i64 { return 32; } fn both(a: u8[16], b: u8[32]) -> i64 { return h(a) + h(b); }",
        "return (h__u8_a16 a) + (h__u8_a32 b)",
        "mangle_fixed_len_ok",
        rel,
    );
    check_emit(
        "fn get4(c: i64&) -> i64 { c += 4; return 99; } fn go(c: i64&) -> i64 { c = get4(c); return c; }",
        "c := _h0\n  c := _h1",
        "mut_ref_self_assign_ok",
        rel,
    );
    check_emit(
        "fn get4(c: i64&) -> u32 { c += 4; return 7; } fn go(c: i64&) -> u64 { var y: u64 = get4(c); y = get4(c); return y; }",
        "let mut y := (Hiss.cast _h",
        "mut_ref_var_widen_ok",
        rel,
    );
    check_emit(
        "fn get4(c: i64&) -> u32 { c += 4; return 7; } fn go(c: i64&) -> i64 { let _: u64 = get4(c); return c; }",
        "c := _h0\n  return (c, c)",
        "mut_ref_discard_widen_ok",
        rel,
    );
    check_emit(
        "fn m(k: i64) -> u8 { return ({ 255 % (1 << k) }) as! u8; }",
        "(Hiss.cast ((← Hiss.emod 255 (Hiss.shl 1 k)) : Int64) : UInt8)",
        "cast_block_expr_lit_ok",
        rel,
    );
    check_emit(
        "fn m(c: bool, k: i64) -> u8 { return (if c { 255 % (1 << k) } else { 1 }) as! u8; }",
        "return (Hiss.cast (_h0 : Int64) : UInt8)",
        "cast_if_lit_ok",
        rel,
    );
    check_emit(
        "fn m(k: i64) -> u8 { return (~(1 << k)) as! u8; }",
        "(Hiss.cast ((~~~(Hiss.shl 1 k)) : Int64) : UInt8)",
        "cast_tilde_shift_lit_ok",
        rel,
    );
    check_emit(
        "fn m() -> u8 { return (-(1 + 2)) as! u8; }",
        "(Hiss.cast ((-(1 + 2)) : Int64) : UInt8)",
        "cast_neg_bin_lit_ok",
        rel,
    );
    check_emit(
        "fn m(k: i64) -> u8 { return (255 % (1 << k)) as u8; }",
        "(Hiss.castChecked ((← Hiss.emod 255 (Hiss.shl 1 k)) : Int64) : Res UInt8)",
        "cast_debug_lit_ok",
        dbg,
    );
    var big_kw: u8[>..] = [];
    big_kw.append("let end: u32[260] = [");
    for i in 260 {
        big_kw.append("3, ");
    }
    big_kw.append("]; fn at(i: i64) -> u32 { return end[i]; }");
    check_emit(big_kw[..], "def «end» : Array UInt32 := (#[end_c0, end_c1] : Array (Array UInt32)).flatten", "chunk_kw_name_ok", rel);
    var big_512: u8[>..] = [];
    big_512.append("let T512: u32[512] = [");
    for i in 512 {
        big_512.append("5, ");
    }
    big_512.append("]; fn at(i: i64) -> u32 { return T512[i]; }");
    check_emit(big_512[..], "def T512 : Array UInt32 := (#[T512_c0, T512_c1] : Array (Array UInt32)).flatten", "chunk_512_exact_ok", rel);
    var big_513: u8[>..] = [];
    big_513.append("let T513: u32[513] = [");
    for i in 513 {
        big_513.append("6, ");
    }
    big_513.append("]; fn at(i: i64) -> u32 { return T513[i]; }");
    check_emit(big_513[..], "def T513 : Array UInt32 := (#[T513_c0, T513_c1, T513_c2] : Array (Array UInt32)).flatten", "chunk_513_ok", rel);
    check_emit(
        "struct section { v: i64 = 0, } fn f(x: section) -> section { return section { v: x.v + 1 }; }",
        "def f (x : «section») : «section»",
        "kw_struct_type_ok",
        rel,
    );
    check_emit(
        "enum open { A, B } fn f(x: open) -> bool { return x == open.A; }",
        "def f (x : «open») : Bool",
        "kw_enum_type_ok",
        rel,
    );
    check_emit(
        "fn set4(d: u8[..4]&, v: const u8[:]) { d.clear(); d.append(v); }",
        "d := (← Hiss.appendBounded d (v) 4)",
        "bounded_append_checked_ok",
        rel,
    );
    check_emit(
        "fn wraps() -> bool { var x = -1; x = x * 4611686018427387904; x = x * 4; return x == 0; }",
        "let mut x : Int64 := -1",
        "untyped_neg_let_ok",
        rel,
    );
    check_emit(
        "fn below() -> bool { let x = 1 - 2; return x < 0; }",
        "let x : Int64 := 1 - 2",
        "untyped_expr_let_ok",
        rel,
    );
    check_emit(
        "fn top() -> bool { let m = 18446744073709551615; return m > 0; }",
        "let m : UInt64 := 18446744073709551615",
        "untyped_u64_let_ok",
        rel,
    );
    check_emit(
        "fn pick(c: bool) -> i64 { var x = if c { return 0; } else { -1 }; return x; }",
        "let mut x : Int64 := default",
        "untyped_if_return_let_ok",
        rel,
    );
    check_emit(
        "let NEG = -3; fn neg() -> bool { return NEG < 0; }",
        "def NEG : Int64 := -3",
        "neg_named_const_ok",
        rel,
    );
    check_emit(
        "let TOP = 1 << 63; fn top() -> bool { return TOP < 0; }",
        "def TOP : Int64 := Hiss.shl 1 63",
        "shift_named_const_ok",
        rel,
    );
    check_emit(
        "let HI = 9223372036854775808 - 1; fn hi() -> u64 { return HI; }",
        "def HI : UInt64 := 9223372036854775808 - 1",
        "u64_named_const_ok",
        rel,
    );
    let qual_src = "namespace codes; let A: i64 = -1; let B: i64 = -2; let LIM: i64 = 5; let HI: i64 = 20; fn code(e: i64) -> i64 { match e { codes::A => 1, codes::B => 2, _ => 0, } } fn many(e: i64) -> i64 { return match e { codes::A, codes::B => 1, -codes::LIM => 2, -codes::HI..-codes::LIM => 3, _ => 0, }; }";
    check_emit(qual_src, "if (_h0 == A) then\n    return 1\n  else if (_h0 == B) then", "match_qual_const_ok", rel);
    check_emit(qual_src, "(if (e == A) || (e == B) then 1", "match_qual_list_ok", rel);
    check_emit(qual_src, "else if (e == (-LIM)) then 2", "match_neg_qual_const_ok", rel);
    check_emit(qual_src, "else if ((e >= (-HI)) && (e < (-LIM))) then 3", "match_neg_qual_range_ok", rel);
    check_emit(qual_src, "def HI : Int64 := 20", "match_pat_const_decl_ok", rel);
}
