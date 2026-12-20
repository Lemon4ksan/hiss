-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Formal proofs over `HissIcuProofs.Gen.Utf8` (translated from goose-icu/kernel/utf8.goose).
import Std.Tactic.BVDecide
import HissIcuProofs.Gen.Utf8

namespace HissIcuProofs.Utf8Props

open Hiss
open HissIcuProofs.Gen.Utf8

-- Concrete ground-truth checks.
#guard is_cont_byte 0x80 == true
#guard is_cont_byte 0xBF == true
#guard is_cont_byte 0xC0 == false
#guard is_high_surrogate 0xD800 == true
#guard is_high_surrogate 0xDBFF == true
#guard is_high_surrogate 0xDC00 == false
#guard is_low_surrogate 0xDC00 == true
#guard is_low_surrogate 0xDFFF == true
#guard is_low_surrogate 0xD800 == false
#guard decode_utf8_fwd #[0x41] 0 false == .ok (0x41, 1, false)
#guard decode_utf8_fwd #[0xC3, 0x28] 0 false == .ok (0xFFFD, 1, true)
#guard decode_utf8_fwd #[0xE2, 0x82, 0xAC] 0 false == .ok (0x20AC, 3, false)
#guard decode_utf8_fwd #[0xF0, 0x9F, 0x98, 0x80] 0 false == .ok (0x1F600, 4, false)
#guard decode_utf8_fwd #[0xED, 0xA0, 0x80] 0 false == .ok (0xFFFD, 3, true)
#guard decode_utf8_fwd #[0xED, 0xA0, 0x80, 0xED, 0xB0, 0x80] 0 false == .ok (0xFFFD, 3, true)
#guard decode_utf8_fwd #[0xED, 0xA0, 0x80, 0xED, 0xB0, 0x80] 0 true == .ok (0x10000, 6, false)
#guard decode_utf8_fwd #[0xED, 0xB0, 0x80] 0 true == .ok (0xFFFD, 1, true)
#guard decode_utf8_fwd #[0xE2, 0x82] 0 false == .ok (0xFFFD, 1, true)
#guard decode_utf8_fwd #[] 0 false == .ok (0xFFFD, 0, true)
#guard decode_utf8_bwd #[0x41] 1 false == .ok (0x41, 0, false)
#guard decode_utf8_bwd #[0xE2, 0x82, 0xAC] 3 false == .ok (0x20AC, 0, false)
#guard decode_utf8_bwd #[0xF0, 0x9F, 0x98, 0x80] 4 false == .ok (0x1F600, 0, false)
#guard decode_utf8_bwd #[0xED, 0xA0, 0x80, 0xED, 0xB0, 0x80] 6 true == .ok (0x10000, 0, false)
#guard decode_utf8_bwd #[0xED, 0xA0, 0x80, 0xED, 0xB0, 0x80] 6 false == .ok (0xFFFD, 5, true)
#guard decode_utf8_bwd #[] 0 false == .ok (0xFFFD, 0, true)
#guard is_utf8_boundary #[0xE2, 0x82, 0xAC] 3 0 == .ok true
#guard is_utf8_boundary #[0xE2, 0x82, 0xAC] 3 1 == .ok false
#guard is_utf8_boundary #[0xE2, 0x82, 0xAC] 3 3 == .ok true
#guard is_utf8_boundary #[0xE2, 0x82, 0xAC] 4 0 == .ok false
#guard eq_ascii_ci #[65, 98, 67] #[97, 66, 99] == .ok true
#guard eq_ascii_ci #[65, 98] #[97, 66, 99] == .ok false

private theorem cast_u32_i64_toInt (x : UInt32) :
    (Hiss.cast x : Int64).toInt = (x.toNat : Int) := by
  have h1 : (Hiss.cast x : Int64).toBitVec = BitVec.ofInt 64 (x.toNat : Int) := rfl
  rw [Int64.toInt, h1, BitVec.toInt_ofInt]
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  unfold Int.bmod
  have hmod : (x.toNat : Int) % (2 ^ 64 : Nat) = (x.toNat : Int) := by
    rw [show (x.toNat : Int) % (2 ^ 64 : Nat) = ((x.toNat % 2 ^ 64 : Nat) : Int) by rfl,
      Nat.mod_eq_of_lt (by omega)]
  dsimp only
  split <;> omega

private theorem cast_i64_u32_toNat (x : Int64) (hlo : 0 ≤ x.toInt) (hhi : x.toInt < 2 ^ 32) :
    (Hiss.cast x : UInt32).toNat = x.toInt.toNat := by
  change (BitVec.ofInt 32 x.toInt).toNat = x.toInt.toNat
  rw [BitVec.toNat_ofInt]
  omega

private theorem int64_toInt_lt (p : Int64) : p.toInt < 2 ^ 63 := by
  have h := BitVec.toInt_lt (x := p.toBitVec)
  simpa only [Int64.toInt, Nat.reduceSub] using h

private theorem raw_2byte_le_7ff (b0 b1 : UInt8) :
    (Hiss.shl ((Hiss.cast b0 : UInt32) &&& 0x1F) 6 ||| ((Hiss.cast b1 : UInt32) &&& 0x3F)).toNat ≤ 0x7FF := by
  rw [shl_u32_nat_eq, show UInt32.ofNat (6 % 32) = 6 from rfl, cast_u8_u32_eq, cast_u8_u32_eq]
  change (UInt32.ofBitVec (b0.toBitVec.setWidth 32) &&& 0x1F) <<< (6 : UInt32) |||
    (UInt32.ofBitVec (b1.toBitVec.setWidth 32) &&& 0x3F) ≤ 0x7FF
  bv_decide

private theorem combined_surrogate_ge_10000 (cp lo : UInt32)
    (hcp : (cp >= 0xD800 && cp <= 0xDBFF) = true)
    (hlo : (lo >= 0xDC00 && lo <= 0xDFFF) = true) :
    0x10000 ≤ ((0x10000 + Hiss.shl (cp - 0xD800) 10) + (lo - 0xDC00)).toNat := by
  rw [shl_u32_nat_eq, show UInt32.ofNat (10 % 32) = 10 from rfl]
  change (0x10000 : UInt32) ≤ (0x10000 + (cp - 0xD800) <<< (10 : UInt32)) + (lo - 0xDC00)
  bv_decide

private theorem int64_add_ofNat_toInt (p : Int64) (k : Nat)
    (hlo : 0 ≤ p.toInt) (hhi : p.toInt + k < 2 ^ 63) :
    (p + Int64.ofNat k).toInt = p.toInt + k := by
  have hk_to : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat_lt (by omega)
  rw [Int64.toInt_add, hk_to]
  unfold Int.bmod
  have hmod : (p.toInt + k) % (Int64.size : Int) = p.toInt + k :=
    Int.emod_eq_of_lt (by omega) (by change p.toInt + k < 2 ^ 64; omega)
  dsimp only
  rw [hmod]
  have hhalf : p.toInt + k < (Int64.size + 1) / 2 := by
    change p.toInt + k < (2 ^ 64 + 1) / 2; omega
  split <;> omega

private theorem int64_sub_one_toInt (p : Int64) (hlo : 0 < p.toInt) :
    (p - 1).toInt = p.toInt - 1 := by
  have h1 : (1 : Int64).toInt = 1 := by decide
  rw [Int64.toInt_sub, h1]
  unfold Int.bmod
  have hhi : p.toInt < 2 ^ 63 := int64_toInt_lt p
  have hmod : (p.toInt - 1) % (Int64.size : Int) = p.toInt - 1 :=
    Int.emod_eq_of_lt (by omega) (by change p.toInt - 1 < 2 ^ 64; omega)
  dsimp only
  rw [hmod]
  have hhalf : p.toInt - 1 < (Int64.size + 1) / 2 := by
    change p.toInt - 1 < (2 ^ 64 + 1) / 2; omega
  split <;> omega

theorem is_utf8_boundary_endpoints (data : Array UInt8) (n : UInt32)
    (hn : n.toNat ≤ data.size) (hsz : data.size < 2 ^ 63) :
    is_utf8_boundary data n 0 = .ok true ∧
    is_utf8_boundary data n n = .ok true := by
  have hlen : (Hiss.len data).toInt = (data.size : Int) := int64_toInt_ofNat_lt hsz
  have hcast : (Hiss.cast n : Int64) ≤ Hiss.len data :=
    Int64.le_iff_toInt_le.mpr (by rw [cast_u32_i64_toInt, hlen]; omega)
  constructor
  · unfold is_utf8_boundary
    have h0 : (0 : UInt32) ≤ n := by bv_decide
    simp [h0, hcast, pure, Except.pure]
  · unfold is_utf8_boundary
    simp [hcast, pure, Except.pure]

theorem decode_raw_seq_bounds_safety (data : Array UInt8) (pos : Int64)
    (hlo : 0 ≤ pos.toInt) (hhi : pos.toInt.toNat < data.size)
    (hmax : pos.toInt + 3 < 2 ^ 63) (hsz : data.size < 2 ^ 63) :
    ∃ cp step bad,
      decode_raw_seq data pos = .ok (cp, step, bad) ∧
      1 ≤ step.toInt ∧
      step.toInt ≤ 4 ∧
      pos.toInt + step.toInt ≤ data.size ∧
      (bad = false → ¬ (0xD800 ≤ cp.toNat ∧ cp.toNat ≤ 0xDFFF)) ∧
      (is_high_surrogate cp = true → step = 3 ∧ bad = true) ∧
      (is_low_surrogate cp = true → step = 3 ∧ bad = true) := by
  have hlen : (Hiss.len data).toInt = (data.size : Int) := int64_toInt_ofNat_lt hsz
  have h1 : (pos + 1).toInt = pos.toInt + 1 := by simpa using int64_add_ofNat_toInt pos 1 hlo (by omega)
  have h2 : (pos + 2).toInt = pos.toInt + 2 := by simpa using int64_add_ofNat_toInt pos 2 hlo (by omega)
  have h3 : (pos + 3).toInt = pos.toInt + 3 := by simpa using int64_add_ofNat_toInt pos 3 hlo (by omega)
  have h1_i : (1 : Int64).toInt = 1 := by decide
  have h2_i : (2 : Int64).toInt = 2 := by decide
  have h3_i : (3 : Int64).toInt = 3 := by decide
  have h4_i : (4 : Int64).toInt = 4 := by decide
  have hrepl_nh : is_high_surrogate UNICODE_REPLACEMENT = false := by decide
  have hrepl_nl : is_low_surrogate UNICODE_REPLACEMENT = false := by decide
  unfold decode_raw_seq
  rw [Hiss.get_of_bounds data pos hlo hhi]
  dsimp only [bind, Except.bind, pure, Except.pure]
  generalize data[pos.toInt.toNat] = b0u
  by_cases h_ascii : (Hiss.cast b0u : UInt32) < 0x80
  · refine ⟨Hiss.cast b0u, 1, false, by simp only [h_ascii, ↓reduceIte], by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro _; have : (Hiss.cast b0u : UInt32).toNat < 0x80 := h_ascii; omega
    · intro hh; simp only [is_high_surrogate, Id.run, pure, Pure.pure] at hh; bv_decide
    · intro hh; simp only [is_low_surrogate, Id.run, pure, Pure.pure] at hh; bv_decide
  rw [ite_eq_right h_ascii]
  by_cases h2b : ((((Hiss.cast b0u : UInt32) &&& 0xE0) == 0xC0) && decide (pos + 1 < Hiss.len data)) = true
  · have h2b_parts := Bool.and_eq_true _ _ |>.mp h2b
    have hpos1 : pos.toInt + 1 < data.size := by
      have := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true h2b_parts.2); omega
    rw [ite_eq_left h2b]
    rw [Hiss.get_of_bounds data (pos + 1) (by omega) (by omega)]
    dsimp only [bind, Except.bind, pure, Except.pure]
    generalize data[(pos + 1).toInt.toNat] = b1u
    by_cases hcont1 : (((Hiss.cast b1u : UInt32) &&& 0xC0) == 0x80) = true
    · rw [ite_eq_left hcont1]
      let v : UInt32 := Hiss.shl ((Hiss.cast b0u : UInt32) &&& 0x1F) 6 ||| ((Hiss.cast b1u : UInt32) &&& 0x3F)
      by_cases hv : v >= 0x80
      · refine ⟨v, 2, false, by simp only [v, hv, ↓reduceIte], by omega, by omega, by omega, ?_, ?_, ?_⟩
        · intro _
          have hvlt : v.toNat ≤ 0x7FF := raw_2byte_le_7ff b0u b1u
          omega
        · intro hh
          have hvlt : v.toNat ≤ 0x7FF := raw_2byte_le_7ff b0u b1u
          have hge : 0xD800 ≤ v.toNat := by
            simp only [is_high_surrogate, Id.run, pure, Pure.pure, Bool.and_eq_true, decide_eq_true_eq] at hh
            exact UInt32.le_iff_toNat_le.mp hh.1
          omega
        · intro hh
          have hvlt : v.toNat ≤ 0x7FF := raw_2byte_le_7ff b0u b1u
          have hge : 0xDC00 ≤ v.toNat := by
            simp only [is_low_surrogate, Id.run, pure, Pure.pure, Bool.and_eq_true, decide_eq_true_eq] at hh
            exact UInt32.le_iff_toNat_le.mp hh.1
          omega
      · refine ⟨UNICODE_REPLACEMENT, 1, true, by simp only [v, hv, ↓reduceIte], by omega, by omega, by omega,
          by simp, by simp [hrepl_nh], by simp [hrepl_nl]⟩
    · rw [ite_eq_right hcont1]
      exact ⟨UNICODE_REPLACEMENT, 1, true, rfl, by omega, by omega, by omega,
        by simp, by simp [hrepl_nh], by simp [hrepl_nl]⟩
  rw [ite_eq_right h2b]
  by_cases h3b : ((((Hiss.cast b0u : UInt32) &&& 0xF0) == 0xE0) && decide (pos + 2 < Hiss.len data)) = true
  · have h3b_parts := Bool.and_eq_true _ _ |>.mp h3b
    have hpos2 : pos.toInt + 2 < data.size := by
      have := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true h3b_parts.2); omega
    rw [ite_eq_left h3b]
    rw [Hiss.get_of_bounds data (pos + 1) (by omega) (by omega)]
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [Hiss.get_of_bounds data (pos + 2) (by omega) (by omega)]
    dsimp only [bind, Except.bind, pure, Except.pure]
    generalize data[(pos + 1).toInt.toNat] = b1u
    generalize data[(pos + 2).toInt.toNat] = b2u
    by_cases hcont : ((((Hiss.cast b1u : UInt32) &&& 0xC0) == 0x80) && (((Hiss.cast b2u : UInt32) &&& 0xC0) == 0x80)) = true
    · rw [ite_eq_left hcont]
      let v : UInt32 := (Hiss.shl ((Hiss.cast b0u : UInt32) &&& 0x0F) 12 |||
        Hiss.shl ((Hiss.cast b1u : UInt32) &&& 0x3F) 6) ||| ((Hiss.cast b2u : UInt32) &&& 0x3F)
      by_cases hv : v >= 0x800
      · let is_sur : Bool := decide (v >= 0xD800) && decide (v <= 0xDFFF)
        refine ⟨v, 3, is_sur, by simp only [v, is_sur, hv, ↓reduceIte], by omega, by omega, by omega, ?_, ?_, ?_⟩
        · intro hns
          simp only [is_sur, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hns
          rcases hns with hlt | hgt
          · intro ⟨hge, _⟩; exact hlt (UInt32.le_iff_toNat_le.mpr hge)
          · intro ⟨_, hle⟩; exact hgt (UInt32.le_iff_toNat_le.mpr hle)
        · intro hh
          refine ⟨rfl, ?_⟩
          simp only [is_high_surrogate, Id.run, pure, Pure.pure] at hh
          simp only [is_sur]; bv_decide
        · intro hh
          refine ⟨rfl, ?_⟩
          simp only [is_low_surrogate, Id.run, pure, Pure.pure] at hh
          simp only [is_sur]; bv_decide
      · refine ⟨UNICODE_REPLACEMENT, 1, true, by simp only [v, hv, ↓reduceIte], by omega, by omega, by omega,
          by simp, by simp [hrepl_nh], by simp [hrepl_nl]⟩
    · rw [ite_eq_right hcont]
      exact ⟨UNICODE_REPLACEMENT, 1, true, rfl, by omega, by omega, by omega,
        by simp, by simp [hrepl_nh], by simp [hrepl_nl]⟩
  rw [ite_eq_right h3b]
  by_cases h4b : ((((Hiss.cast b0u : UInt32) &&& 0xF8) == 0xF0) && decide (pos + 3 < Hiss.len data)) = true
  · have h4b_parts := Bool.and_eq_true _ _ |>.mp h4b
    have hpos3 : pos.toInt + 3 < data.size := by
      have := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true h4b_parts.2); omega
    rw [ite_eq_left h4b]
    rw [Hiss.get_of_bounds data (pos + 1) (by omega) (by omega)]
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [Hiss.get_of_bounds data (pos + 2) (by omega) (by omega)]
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [Hiss.get_of_bounds data (pos + 3) (by omega) (by omega)]
    dsimp only [bind, Except.bind, pure, Except.pure]
    generalize data[(pos + 1).toInt.toNat] = b1u
    generalize data[(pos + 2).toInt.toNat] = b2u
    generalize data[(pos + 3).toInt.toNat] = b3u
    by_cases hcont : (((((Hiss.cast b1u : UInt32) &&& 0xC0) == 0x80) && (((Hiss.cast b2u : UInt32) &&& 0xC0) == 0x80)) &&
        (((Hiss.cast b3u : UInt32) &&& 0xC0) == 0x80)) = true
    · rw [ite_eq_left hcont]
      let v : UInt32 := ((Hiss.shl ((Hiss.cast b0u : UInt32) &&& 0x07) 18 |||
        Hiss.shl ((Hiss.cast b1u : UInt32) &&& 0x3F) 12) |||
        Hiss.shl ((Hiss.cast b2u : UInt32) &&& 0x3F) 6) ||| ((Hiss.cast b3u : UInt32) &&& 0x3F)
      by_cases hv : (decide (v >= 0x10000) && decide (v <= 0x10FFFF)) = true
      · refine ⟨v, 4, false, by simp only [v, hv, ↓reduceIte], by omega, by omega, by omega, ?_, ?_, ?_⟩
        · intro _
          have hv_parts := Bool.and_eq_true _ _ |>.mp hv
          have : (0x10000 : Nat) ≤ v.toNat := UInt32.le_iff_toNat_le.mp (of_decide_eq_true hv_parts.1)
          omega
        · intro hh
          have hv_parts := Bool.and_eq_true _ _ |>.mp hv
          have hge : (0x10000 : Nat) ≤ v.toNat := UInt32.le_iff_toNat_le.mp (of_decide_eq_true hv_parts.1)
          have hle : v.toNat ≤ 0xDBFF := by
            simp only [is_high_surrogate, Id.run, pure, Pure.pure, Bool.and_eq_true, decide_eq_true_eq] at hh
            exact UInt32.le_iff_toNat_le.mp hh.2
          omega
        · intro hh
          have hv_parts := Bool.and_eq_true _ _ |>.mp hv
          have hge : (0x10000 : Nat) ≤ v.toNat := UInt32.le_iff_toNat_le.mp (of_decide_eq_true hv_parts.1)
          have hle : v.toNat ≤ 0xDFFF := by
            simp only [is_low_surrogate, Id.run, pure, Pure.pure, Bool.and_eq_true, decide_eq_true_eq] at hh
            exact UInt32.le_iff_toNat_le.mp hh.2
          omega
      · refine ⟨UNICODE_REPLACEMENT, 1, true, by dsimp only [v] at hv; exact ite_eq_right hv, by omega, by omega, by omega,
          by simp, by simp [hrepl_nh], by simp [hrepl_nl]⟩
    · rw [ite_eq_right hcont]
      exact ⟨UNICODE_REPLACEMENT, 1, true, rfl, by omega, by omega, by omega,
        by simp, by simp [hrepl_nh], by simp [hrepl_nl]⟩
  rw [ite_eq_right h4b]
  exact ⟨UNICODE_REPLACEMENT, 1, true, rfl, by omega, by omega, by omega,
    by simp, by simp [hrepl_nh], by simp [hrepl_nl]⟩

/-- When `pos` is near `Int64.max` (without `pos.toInt + 3 < 2 ^ 63`), `pos + 2` in
`decode_raw_seq` wraps to `Int64.min < Hiss.len data`, causing `Hiss.get data (pos + 1)` to
abort with `.error .outOfBounds` instead of returning a replacement codepoint. -/
theorem decode_raw_seq_int64_wrap_oob (data : Array UInt8)
    (hsz : data.size = 2 ^ 63 - 1)
    (hb0 : data[2 ^ 63 - 2]'(by omega) = 0xE0) :
    decode_raw_seq data (Int64.ofNat (2 ^ 63 - 2)) = .error .outOfBounds := by
  have hpos_to : (Int64.ofNat (2 ^ 63 - 2)).toInt = 2 ^ 63 - 2 := int64_toInt_ofNat_lt (by omega)
  have hlen : (Hiss.len data).toInt = 2 ^ 63 - 1 := by
    rw [Hiss.len, int64_toInt_ofNat_lt (by omega), hsz]; omega
  have hwrap : Int64.ofNat (2 ^ 63 - 2) + 2 < Hiss.len data := by
    apply Int64.lt_iff_toInt_lt.mpr
    have hp2 : (Int64.ofNat (2 ^ 63 - 2) + 2).toInt = -(2 ^ 63) := by decide
    omega
  have hno2 : (((Hiss.cast (0xE0 : UInt8) : UInt32) &&& 0xE0) == 0xC0) = false := by decide
  have hyes3 : (((Hiss.cast (0xE0 : UInt8) : UInt32) &&& 0xF0) == 0xE0) = true := by decide
  have hno_ascii : ¬ ((Hiss.cast (0xE0 : UInt8) : UInt32) < 0x80) := by decide
  have hoob : Hiss.get data (Int64.ofNat (2 ^ 63 - 2) + 1) = .error .outOfBounds := by
    apply Hiss.get_of_ge
    · have hp1 : (Int64.ofNat (2 ^ 63 - 2) + 1).toInt = 2 ^ 63 - 1 := by decide
      omega
    · have hp1 : (Int64.ofNat (2 ^ 63 - 2) + 1).toInt = 2 ^ 63 - 1 := by decide
      omega
  unfold decode_raw_seq
  rw [Hiss.get_of_bounds data (Int64.ofNat (2 ^ 63 - 2)) (by omega) (by omega)]
  have hidx : (Int64.ofNat (2 ^ 63 - 2)).toInt.toNat = 2 ^ 63 - 2 := by omega
  simp only [hidx, hb0, bind, Except.bind, hno_ascii, hno2, hyes3,
    Bool.false_and, Bool.true_and, ↓reduceIte, Bool.false_eq_true]
  rw [ite_eq_left (decide_eq_true hwrap), hoob]

/-- `decode_utf8_fwd` strictly advances `pos` (assuming `data.size < 2 ^ 32` so the `u32` cursor
does not wrap) and never returns a lone surrogate with `malformed = false`. -/
theorem decode_utf8_fwd_advances_and_no_lone_surrogate (data : Array UInt8) (pos : UInt32)
    (wtf8_combine : Bool) (hhi : pos.toNat < data.size) (hsz : data.size < 2 ^ 32) :
    ∃ cp next_pos malformed,
      decode_utf8_fwd data pos wtf8_combine = .ok (cp, next_pos, malformed) ∧
      pos.toNat < next_pos.toNat ∧
      next_pos.toNat ≤ data.size ∧
      (malformed = false → ¬ (0xD800 ≤ cp.toNat ∧ cp.toNat ≤ 0xDFFF)) := by
  have hp_to : (Hiss.cast pos : Int64).toInt = (pos.toNat : Int) := cast_u32_i64_toInt pos
  have hlen : (Hiss.len data).toInt = (data.size : Int) := int64_toInt_ofNat_lt (by omega)
  have hguard : (decide ((Hiss.cast pos : Int64) ≥ 0) && decide ((Hiss.cast pos : Int64) < Hiss.len data)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · change (0 : Int64) ≤ Hiss.cast pos
      exact Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
    · exact Int64.lt_iff_toInt_lt.mpr (by omega)
  obtain ⟨cp, step, raw_bad, hraw, hstep_lo, hstep_hi, hstep_end, hraw_ns, _, _⟩ :=
    decode_raw_seq_bounds_safety data (Hiss.cast pos : Int64) (by omega) (by omega) (by omega) (by omega)
  have hps_to : ((Hiss.cast pos : Int64) + step).toInt = (pos.toNat : Int) + step.toInt := by
    rw [Int64.toInt_add, hp_to]
    unfold Int.bmod
    have hmod : ((pos.toNat : Int) + step.toInt) % (Int64.size : Int) = (pos.toNat : Int) + step.toInt :=
      Int.emod_eq_of_lt (by omega) (by change (pos.toNat : Int) + step.toInt < 2 ^ 64; omega)
    dsimp only; rw [hmod]
    have hhalf : (pos.toNat : Int) + step.toInt < (Int64.size + 1) / 2 := by
      change (pos.toNat : Int) + step.toInt < (2 ^ 64 + 1) / 2; omega
    split <;> omega
  have hps_u32 : (Hiss.cast ((Hiss.cast pos : Int64) + step) : UInt32).toNat = pos.toNat + step.toInt.toNat := by
    rw [cast_i64_u32_toNat _ (by omega) (by omega)]; omega
  unfold decode_utf8_fwd
  simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hraw, bind, Except.bind, pure, Except.pure]
  by_cases hh : (is_high_surrogate cp && decide ((Hiss.cast pos : Int64) + step < Hiss.len data)) = true
  · have hh_parts := Bool.and_eq_true _ _ |>.mp hh
    have hps_lt : ((Hiss.cast pos : Int64) + step).toInt.toNat < data.size := by
      have := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true hh_parts.2); omega
    rw [ite_eq_left hh]
    cases wtf8_combine
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨UNICODE_REPLACEMENT, Hiss.cast ((Hiss.cast pos : Int64) + step), true, rfl, by omega, by omega, by simp⟩
    · simp only [↓reduceIte]
      obtain ⟨lo, step2, _, hraw2, hstep2_lo, hstep2_hi, hstep2_end, _, _, _⟩ :=
        decode_raw_seq_bounds_safety data ((Hiss.cast pos : Int64) + step) (by omega) hps_lt (by omega) (by omega)
      rw [hraw2]
      dsimp only [bind, Except.bind, pure, Except.pure]
      by_cases hlo : is_low_surrogate lo = true
      · rw [ite_eq_left hlo]
        have hpss_to : (((Hiss.cast pos : Int64) + step) + step2).toInt = (pos.toNat : Int) + step.toInt + step2.toInt := by
          rw [Int64.toInt_add, hps_to]
          unfold Int.bmod
          have hmod : ((pos.toNat : Int) + step.toInt + step2.toInt) % (Int64.size : Int) =
              (pos.toNat : Int) + step.toInt + step2.toInt :=
            Int.emod_eq_of_lt (by omega) (by change (pos.toNat : Int) + step.toInt + step2.toInt < 2 ^ 64; omega)
          dsimp only; rw [hmod]
          have hhalf : (pos.toNat : Int) + step.toInt + step2.toInt < (Int64.size + 1) / 2 := by
            change (pos.toNat : Int) + step.toInt + step2.toInt < (2 ^ 64 + 1) / 2; omega
          split <;> omega
        have hpss_u32 : (Hiss.cast (((Hiss.cast pos : Int64) + step) + step2) : UInt32).toNat =
            pos.toNat + step.toInt.toNat + step2.toInt.toNat := by
          rw [cast_i64_u32_toNat _ (by omega) (by omega)]; omega
        let combined : UInt32 := (0x10000 + Hiss.shl (cp - 0xD800) 10) + (lo - 0xDC00)
        refine ⟨combined, Hiss.cast (((Hiss.cast pos : Int64) + step) + step2), false, rfl, by omega, by omega, ?_⟩
        intro _
        have hcomb_ge : (0x10000 : Nat) ≤ combined.toNat :=
          combined_surrogate_ge_10000 cp lo hh_parts.1 hlo
        omega
      · rw [ite_eq_right hlo]
        exact ⟨UNICODE_REPLACEMENT, Hiss.cast ((Hiss.cast pos : Int64) + step), true, rfl, by omega, by omega, by simp⟩
  rw [ite_eq_right hh]
  cases hrb : raw_bad
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨cp, Hiss.cast ((Hiss.cast pos : Int64) + step), false, rfl, by omega, by omega, fun _ => hraw_ns hrb⟩
  · simp only [↓reduceIte]
    let next_step : Int64 := if is_low_surrogate cp then 1 else step
    have hns_lo : 1 ≤ next_step.toInt := by
      dsimp only [next_step]; split
      · decide
      · omega
    have hns_hi : next_step.toInt ≤ step.toInt := by
      have h1_i : (1 : Int64).toInt = 1 := by decide
      dsimp only [next_step]; split
      · omega
      · omega
    have hpns_to : ((Hiss.cast pos : Int64) + next_step).toInt = (pos.toNat : Int) + next_step.toInt := by
      rw [Int64.toInt_add, hp_to]
      unfold Int.bmod
      have hmod : ((pos.toNat : Int) + next_step.toInt) % (Int64.size : Int) = (pos.toNat : Int) + next_step.toInt :=
        Int.emod_eq_of_lt (by omega) (by change (pos.toNat : Int) + next_step.toInt < 2 ^ 64; omega)
      dsimp only; rw [hmod]
      have hhalf : (pos.toNat : Int) + next_step.toInt < (Int64.size + 1) / 2 := by
        change (pos.toNat : Int) + next_step.toInt < (2 ^ 64 + 1) / 2; omega
      split <;> omega
    have hpns_u32 : (Hiss.cast ((Hiss.cast pos : Int64) + next_step) : UInt32).toNat =
        pos.toNat + next_step.toInt.toNat := by
      rw [cast_i64_u32_toNat _ (by omega) (by omega)]; omega
    exact ⟨UNICODE_REPLACEMENT, Hiss.cast ((Hiss.cast pos : Int64) + next_step), true, rfl, by omega, by omega, by simp⟩

/-- When `data[pos - 1]` is ASCII (`< 0x80`), `decode_utf8_bwd` at `pos` and `decode_utf8_fwd`
at `pos - 1` agree on `(cp, false)` and step between `pos - 1` and `pos`.
Note: the non-ASCII branch of `decode_utf8_bwd` calls `rewind_lead`, which `hiss 0.2.0`
(`emit/lean.goose:718-733`) emits using `repeat ... break` (`Lean.Loop.forIn` -> `repeatM`),
so non-ASCII retreat is checked by `#guard` above rather than a kernel proof. -/
theorem decode_utf8_bwd_ascii_roundtrip (data : Array UInt8) (pos : UInt32) (wtf8_combine : Bool)
    (hlo : 0 < pos.toNat) (hhi : pos.toNat ≤ data.size) (hsz : data.size < 2 ^ 63)
    (hascii : data[pos.toNat - 1]'(by omega) < 0x80) :
    let b := data[pos.toNat - 1]'(by omega)
    let cp : UInt32 := Hiss.cast b
    decode_utf8_bwd data pos wtf8_combine = .ok (cp, pos - 1, false) ∧
    decode_utf8_fwd data (pos - 1) wtf8_combine = .ok (cp, pos, false) := by
  dsimp only
  have hlen : (Hiss.len data).toInt = (data.size : Int) := int64_toInt_ofNat_lt hsz
  have hp_to : (Hiss.cast pos : Int64).toInt = (pos.toNat : Int) := cast_u32_i64_toInt pos
  have hpm1_i64 : ((Hiss.cast pos : Int64) - 1).toInt = (pos.toNat : Int) - 1 := by
    rw [int64_sub_one_toInt _ (by omega), hp_to]
  have hpm1_u32 : (pos - 1).toNat = pos.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le]
    · rfl
    · exact UInt32.le_iff_toNat_le.mpr hlo
  have hpos_lt : pos.toNat < 2 ^ 32 := pos.toBitVec.isLt
  have hpm1_cast : (Hiss.cast ((Hiss.cast pos : Int64) - 1) : UInt32) = pos - 1 := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (Hiss.cast ((Hiss.cast pos : Int64) - 1) : UInt32).toNat = (pos - 1).toNat
    rw [cast_i64_u32_toNat _ (by omega) (by omega), hpm1_u32]
    omega
  have hguard_bwd : (decide ((Hiss.cast pos : Int64) > 0) && decide ((Hiss.cast pos : Int64) ≤ Hiss.len data)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · change (0 : Int64) < Hiss.cast pos
      exact Int64.lt_iff_toInt_lt.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
    · exact Int64.le_iff_toInt_le.mpr (by omega)
  have hidx_bwd : ((Hiss.cast pos : Int64) - 1).toInt.toNat = pos.toNat - 1 := by omega
  constructor
  · unfold decode_utf8_bwd
    simp only [hguard_bwd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Hiss.get_of_bounds data ((Hiss.cast pos : Int64) - 1) (by omega) (by omega)]
    simp only [hidx_bwd, bind, Except.bind, hascii, ↓reduceIte, pure, Except.pure, hpm1_cast]
  · have hpm1_i_to : (Hiss.cast (pos - 1) : Int64).toInt = (pos.toNat : Int) - 1 := by
      rw [cast_u32_i64_toInt, hpm1_u32]; omega
    have hguard_fwd : (decide ((Hiss.cast (pos - 1) : Int64) ≥ 0) && decide ((Hiss.cast (pos - 1) : Int64) < Hiss.len data)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · change (0 : Int64) ≤ Hiss.cast (pos - 1)
        exact Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
      · exact Int64.lt_iff_toInt_lt.mpr (by omega)
    have hcp_lt : (Hiss.cast (data[pos.toNat - 1]'(by omega)) : UInt32) < 0x80 := by
      simp only [cast_u8_u32_eq, UInt32.lt_iff_toBitVec_lt]
      generalize data[pos.toNat - 1]'(by omega) = bb at hascii ⊢
      bv_decide
    have hnot_hi : is_high_surrogate (Hiss.cast (data[pos.toNat - 1]'(by omega)) : UInt32) = false := by
      simp only [is_high_surrogate, Id.run, pure, Pure.pure, cast_u8_u32_eq]
      generalize data[pos.toNat - 1]'(by omega) = bb at hascii ⊢
      bv_decide
    have hp1_u32 : (Hiss.cast ((Hiss.cast (pos - 1) : Int64) + 1) : UInt32) = pos := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (Hiss.cast ((Hiss.cast (pos - 1) : Int64) + 1) : UInt32).toNat = pos.toNat
      have hadd1 : ((Hiss.cast (pos - 1) : Int64) + 1).toInt = (pos.toNat : Int) := by
        simpa [hpm1_i_to] using int64_add_ofNat_toInt (Hiss.cast (pos - 1) : Int64) 1 (by omega) (by omega)
      rw [cast_i64_u32_toNat _ (by omega) (by omega), hadd1]
      omega
    unfold decode_utf8_fwd
    simp only [hguard_fwd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold decode_raw_seq
    rw [Hiss.get_of_bounds data (Hiss.cast (pos - 1) : Int64) (by omega) (by omega)]
    have hidx_fwd : (Hiss.cast (pos - 1) : Int64).toInt.toNat = pos.toNat - 1 := by omega
    simp only [hidx_fwd, bind, Except.bind, pure, Except.pure]
    rw [ite_eq_left hcp_lt]
    simp only [hnot_hi, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hp1_u32]

end HissIcuProofs.Utf8Props
