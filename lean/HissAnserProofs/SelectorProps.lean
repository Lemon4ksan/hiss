-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Formal proofs over `HissAnserProofs.Gen.SelectorParser` and `HissAnserProofs.Gen.SelectorMatcher`.
import Std.Tactic.BVDecide
import HissAnserProofs.Gen.SelectorParser
import HissAnserProofs.Gen.SelectorMatcher

namespace HissAnserProofs.SelectorProps

open Hiss
open HissAnserProofs.Gen.SelectorParser
open HissAnserProofs.Gen.SelectorMatcher

-- Ground-truth checks for specificity and An+B.
#guard spec_sat_add_u16 65530 10 == 65535
#guard spec_sat_add_u16 10 20 == 30
#guard spec_gt { id := 1, class_attr := 0, tag := 0 } { id := 0, class_attr := 999, tag := 999 } == true
#guard sel_matches_an_plus_b 5 2 1 == .ok true
#guard sel_matches_an_plus_b 4 2 1 == .ok false
#guard sel_matches_an_plus_b 3 0 3 == .ok true
#guard sel_matches_an_plus_b 1 (-2) 5 == .ok true
#guard sel_matches_an_plus_b 2 (-2) 5 == .ok false

-- Edge-case wraparound counterexample discovered by hiss on anser's `sel_matches_an_plus_b`:
-- `idx = 1, a = 1, b = -2147483648` yields `diff = 1 - (-2147483648) = -2147483647 < 0` in 32-bit
-- wrapping release arithmetic, returning `false` even though `1 = 1 * 2147483649 + (-2147483648)`.
#guard sel_matches_an_plus_b 1 1 (-2147483648) == .ok false

theorem sel_an_plus_b_i32_wrap_bug :
    sel_matches_an_plus_b 1 1 (-2147483648) = .ok false := by
  decide

theorem sel_an_plus_b_zero_a (idx b : Int32) :
    sel_matches_an_plus_b idx 0 b = .ok (idx == b) := by
  simp [sel_matches_an_plus_b, pure, Except.pure]

theorem spec_sat_add_u16_comm (a b : UInt16) :
    spec_sat_add_u16 a b = spec_sat_add_u16 b a := by
  simp only [spec_sat_add_u16, cast_u16_u32_eq, cast_u32_u16_eq, Id.run, pure, Pure.pure]
  split <;> split <;> (try apply UInt16.eq_of_toBitVec_eq) <;> bv_decide

theorem spec_sat_add_u16_assoc (a b c : UInt16) :
    spec_sat_add_u16 (spec_sat_add_u16 a b) c = spec_sat_add_u16 a (spec_sat_add_u16 b c) := by
  simp only [spec_sat_add_u16, cast_u16_u32_eq, cast_u32_u16_eq, Id.run, pure, Pure.pure]
  apply UInt16.eq_of_toBitVec_eq
  repeat' split
  all_goals bv_decide

theorem spec_sat_add_u16_zero (a : UInt16) :
    spec_sat_add_u16 a 0 = a := by
  simp only [spec_sat_add_u16, cast_u16_u32_eq, cast_u32_u16_eq, Id.run, pure, Pure.pure]
  split <;> (try apply UInt16.eq_of_toBitVec_eq) <;> bv_decide

theorem spec_sat_add_u16_ge_left (a b : UInt16) :
    a ≤ spec_sat_add_u16 a b := by
  simp only [spec_sat_add_u16, cast_u16_u32_eq, cast_u32_u16_eq, Id.run, pure, Pure.pure]
  split <;> bv_decide

theorem spec_add_comm (a b : Specificity) : spec_add a b = spec_add b a := by
  cases a; cases b
  simp [spec_add, spec_sat_add_u16_comm]

theorem spec_add_assoc (a b c : Specificity) :
    spec_add (spec_add a b) c = spec_add a (spec_add b c) := by
  cases a; cases b; cases c
  simp [spec_add, spec_sat_add_u16_assoc]

theorem spec_add_zero (a : Specificity) :
    spec_add a { id := 0, class_attr := 0, tag := 0 } = a := by
  cases a
  simp [spec_add, spec_sat_add_u16_zero]

theorem spec_gt_irrefl (a : Specificity) : spec_gt a a = false := by
  unfold spec_gt
  simp

theorem spec_gt_asymm (a b : Specificity) (h : spec_gt a b = true) :
    spec_gt b a = false := by
  cases a; cases b
  simp only [spec_gt, bne_iff_ne, Id.run, pure, Pure.pure] at *
  repeat' (first | split at h | split)
  all_goals simp_all [UInt16.lt_iff_toNat_lt]
  all_goals omega

theorem spec_gt_trans (a b c : Specificity)
    (h1 : spec_gt a b = true) (h2 : spec_gt b c = true) :
    spec_gt a c = true := by
  cases a; cases b; cases c
  simp only [spec_gt, bne_iff_ne, Id.run, pure, Pure.pure] at *
  repeat' (first | split at h1 | split at h2 | split)
  all_goals simp_all [UInt16.lt_iff_toNat_lt]
  all_goals omega

theorem sel_hex_val_lt_16 (b : UInt8)
    (h : (b >= 48 && b <= 57) || (b >= 97 && b <= 102) || (b >= 65 && b <= 70)) :
    sel_hex_val b < 16 := by
  simp only [sel_hex_val, cast_u8_u32_eq, Id.run, pure, Pure.pure]
  split <;> try bv_decide
  split <;> bv_decide

-- Exact `sel_hex_val` behavior on valid ranges and invalid bytes (wrapping fallback).
theorem sel_hex_val_digit (b : UInt8) (h1 : 48 ≤ b) (h2 : b ≤ 57) :
    sel_hex_val b = (Hiss.cast (b - 48) : UInt32) := by
  simp only [sel_hex_val, Id.run, pure, Pure.pure]
  have hc : (decide (b ≥ 48) && decide (b ≤ 57)) = true := by bv_decide
  simp [hc]

theorem sel_hex_val_lower (b : UInt8) (h1 : 97 ≤ b) (h2 : b ≤ 102) :
    sel_hex_val b = (Hiss.cast ((b - 97) + 10) : UInt32) := by
  simp only [sel_hex_val, Id.run, pure, Pure.pure]
  have hnd : (decide (b ≥ 48) && decide (b ≤ 57)) = false := by bv_decide
  have hlc : (decide (b ≥ 97) && decide (b ≤ 102)) = true := by bv_decide
  simp [hnd, hlc]

theorem sel_hex_val_upper (b : UInt8) (h1 : 65 ≤ b) (h2 : b ≤ 70) :
    sel_hex_val b = (Hiss.cast ((b - 65) + 10) : UInt32) := by
  simp only [sel_hex_val, Id.run, pure, Pure.pure]
  have hnd : (decide (b ≥ 48) && decide (b ≤ 57)) = false := by bv_decide
  have hnl : (decide (b ≥ 97) && decide (b ≤ 102)) = false := by bv_decide
  simp [hnd, hnl]

/-- Outside `'0'..'9'` and `'a'..'f'`, `sel_hex_val` falls through to `(b - 65) + 10` in
wrapping `UInt8` arithmetic without checking `'A'..'F'`. -/
theorem sel_hex_val_invalid_wraps (b : UInt8)
    (h : ¬ ((b >= 48 && b <= 57) || (b >= 97 && b <= 102))) :
    sel_hex_val b = (Hiss.cast ((b - 65) + 10) : UInt32) := by
  simp only [sel_hex_val, Id.run, pure, Pure.pure]
  have hnd : (decide (b ≥ 48) && decide (b ≤ 57)) = false := by bv_decide
  have hnl : (decide (b ≥ 97) && decide (b ≤ 102)) = false := by bv_decide
  simp [hnd, hnl]

theorem sel_hex_val_non_hex_witnesses :
    sel_hex_val 0 = 201 ∧ sel_hex_val 64 = 9 ∧ sel_hex_val 103 = 48 := by
  decide

-- Identifier character-class specifications.
theorem sel_is_ident_start_iff (b : UInt8) :
    sel_is_ident_start b = true ↔
      (97 ≤ b ∧ b ≤ 122) ∨ (65 ≤ b ∧ b ≤ 90) ∨
      b = 95 ∨ b = 45 ∨ b = 92 ∨ 0x80 ≤ b := by
  simp [sel_is_ident_start, is_ascii_alpha, Id.run, pure, Pure.pure, or_assoc]

theorem sel_is_ident_char_eq (b : UInt8) :
    sel_is_ident_char b = (sel_is_ident_start b || is_ascii_digit b) := by
  simp only [sel_is_ident_char, sel_is_ident_start, is_ascii_alnum, is_ascii_alpha,
    is_ascii_digit, Id.run, pure, Pure.pure]
  bv_decide

theorem sel_is_ident_start_implies_ident_char (b : UInt8) :
    sel_is_ident_start b = true → sel_is_ident_char b = true := by
  rw [sel_is_ident_char_eq]
  intro h; simp [h]

theorem sel_digit_char_not_start (b : UInt8) (h1 : 48 ≤ b) (h2 : b ≤ 57) :
    sel_is_ident_start b = false ∧ sel_is_ident_char b = true := by
  constructor
  · simp only [sel_is_ident_start, is_ascii_alpha, Id.run, pure, Pure.pure]; bv_decide
  · rw [sel_is_ident_char_eq]; simp only [is_ascii_digit, Id.run, pure, Pure.pure]; bv_decide

theorem sel_is_ident_char_rejects_ascii_ws (b : UInt8)
    (h : b = 32 ∨ b = 9 ∨ b = 10 ∨ b = 13 ∨ b = 0x0C) :
    sel_is_ident_char b = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

-- Additional `sel_matches_an_plus_b` overflow, safety, and non-overflow correctness theorems.
-- Counterexample when `a = -1, b = i32.min`: `diff = 0 - (-2^31)` wraps to `-2^31 ≤ 0`,
-- giving a false positive even though `-2^31 - n ≤ -2^31 < 0` for every `n : Nat`.
theorem sel_an_plus_b_i32_min_neg_wrap_bug :
    sel_matches_an_plus_b 0 (-1) (-2147483648) = .ok true := by
  decide

-- Counterexample when `a = i32.min`: `diff = 1 - (-2^31 + 1)` wraps to `-2^31 ≤ 0`,
-- giving a false positive even though `1 > -2^31 + 1` and `a < 0`.
theorem sel_an_plus_b_a_min_wrap_bug :
    sel_matches_an_plus_b 1 (-2147483648) (-2147483647) = .ok true := by
  decide

/-- `sel_matches_an_plus_b` never aborts (even for `a = Int32.minValue`), because `a == 0`
exits early and in 32-bit wrapping arithmetic `-Int32.minValue = Int32.minValue ≠ 0`. -/
theorem sel_matches_an_plus_b_never_error (idx a b : Int32) :
    ∃ r, sel_matches_an_plus_b idx a b = .ok r := by
  unfold sel_matches_an_plus_b
  by_cases ha0 : (a == 0) = true
  · simp [ha0, pure, Except.pure]
  · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
    have ha_ne : a.toInt ≠ 0 := by
      intro hz
      apply ha0
      have : a = 0 := by
        rw [← Int32.toBitVec_inj]
        exact BitVec.eq_of_toInt_eq (by simpa using hz)
      simp [this]
    by_cases hap : a > 0
    · simp only [hap, ↓reduceIte]
      by_cases hd : idx - b >= 0
      · simp only [hd, ↓reduceIte, Hiss.emod, goose_int_toInt_i32, ha_ne, beq_iff_eq,
          ↓reduceIte, bind, Except.bind, pure, Except.pure]
        exact ⟨_, rfl⟩
      · simp [hd, pure, Except.pure]
    · simp only [hap, ↓reduceIte]
      have hna_ne : (-a).toInt ≠ 0 := by
        intro hz
        have : -a = 0 := by
          apply Int32.toBitVec_inj.mp
          apply BitVec.eq_of_toInt_eq
          change (-a).toInt = (0 : Int32).toInt
          rw [hz]; decide
        have ha_eq : a = 0 := by
          have := congrArg Neg.neg this
          simpa using this
        exact ha_ne (by simp [ha_eq])
      by_cases hd : idx - b <= 0
      · simp only [hd, ↓reduceIte, Hiss.emod, goose_int_toInt_i32, hna_ne, beq_iff_eq,
          ↓reduceIte, bind, Except.bind, pure, Except.pure]
        exact ⟨_, rfl⟩
      · simp [hd, pure, Except.pure]

theorem sel_matches_an_plus_b_a_min_never_aborts (idx b : Int32) :
    ∃ r, sel_matches_an_plus_b idx (-2147483648) b = .ok r :=
  sel_matches_an_plus_b_never_error idx (-2147483648) b

private theorem int32_toInt_of_range {x : Int} (hlo : -(2 ^ 31 : Int) ≤ x) (hhi : x < 2 ^ 31) :
    (Int32.ofBitVec (BitVec.ofInt 32 x)).toInt = x := by
  change (BitVec.ofInt 32 x).toInt = x
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  dsimp only
  split <;> omega

private theorem int32_sub_toInt_exact (x y : Int32)
    (hlo : -(2 ^ 31 : Int) ≤ x.toInt - y.toInt) (hhi : x.toInt - y.toInt < 2 ^ 31) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [Int32.toInt_sub]
  unfold Int.bmod
  dsimp only
  split <;> omega

private theorem int32_neg_toInt_exact (x : Int32) (h : -(2 ^ 31 : Int) < x.toInt) :
    (-x).toInt = -x.toInt := by
  have hx_lt : x.toInt < 2 ^ 31 := by
    have := BitVec.toInt_lt (x := x.toBitVec)
    simpa only [Int32.toInt, Nat.reduceSub] using this
  have hsub := int32_sub_toInt_exact 0 x (by rw [show (0 : Int32).toInt = 0 by decide]; omega)
    (by rw [show (0 : Int32).toInt = 0 by decide]; omega)
  simpa [show (0 : Int32).toInt = 0 by decide] using hsub

/-- Exact CSS An+B semantics when `idx - b` does not overflow `Int32` (and stays strictly above
`Int32.minValue` so `-diff` does not wrap) and `a ≠ Int32.minValue`. -/
theorem sel_matches_an_plus_b_correct (idx a b : Int32)
    (hdiff_lo : -(2 ^ 31 : Int) < idx.toInt - b.toInt)
    (hdiff_hi : idx.toInt - b.toInt < 2 ^ 31)
    (ha_min : a.toInt ≠ -(2 ^ 31 : Int)) :
    sel_matches_an_plus_b idx a b = .ok true ↔
      ∃ n : Nat, idx.toInt = a.toInt * (n : Int) + b.toInt := by
  have hdiff_to : (idx - b).toInt = idx.toInt - b.toInt :=
    int32_sub_toInt_exact idx b (by omega) hdiff_hi
  have hneg_diff_to : (-(idx - b)).toInt = -(idx.toInt - b.toInt) := by
    have := int32_neg_toInt_exact (idx - b) (by rw [hdiff_to]; omega)
    rwa [hdiff_to] at this
  have hzero_i : (0 : Int32).toInt = 0 := by decide
  unfold sel_matches_an_plus_b
  by_cases ha0 : (a == 0) = true
  · have ha_eq : a.toInt = 0 := by
      have : a = 0 := beq_iff_eq.mp ha0
      simp [this, hzero_i]
    simp only [ha0, ↓reduceIte, pure, Except.pure, Except.ok.injEq, beq_iff_eq,
      ha_eq, Int.zero_mul, Int.zero_add]
    constructor
    · intro h; exact ⟨0, by rw [h]⟩
    · intro ⟨_, hn⟩
      apply Int32.toBitVec_inj.mp
      exact BitVec.eq_of_toInt_eq hn
  · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
    have ha_ne : a.toInt ≠ 0 := by
      intro hz
      apply ha0
      have : a = 0 := by
        apply Int32.toBitVec_inj.mp
        apply BitVec.eq_of_toInt_eq
        change a.toInt = (0 : Int32).toInt
        rw [hz, hzero_i]
      simp [this]
    have ha_lo : -(2 ^ 31 : Int) < a.toInt := by
      have hge := BitVec.le_toInt (x := a.toBitVec)
      change -(2 ^ 31 : Int) ≤ a.toInt at hge
      omega
    have ha_hi : a.toInt < 2 ^ 31 := by
      have := BitVec.toInt_lt (x := a.toBitVec)
      simpa only [Int32.toInt, Nat.reduceSub] using this
    by_cases hap : a > 0
    · have hap_i : 0 < a.toInt := by
        have := Int32.lt_iff_toInt_lt.mp hap; omega
      simp only [hap, ↓reduceIte]
      by_cases hd : idx - b >= 0
      · have hd_i : 0 ≤ idx.toInt - b.toInt := by
          have := Int32.le_iff_toInt_le.mp (show (0 : Int32) ≤ idx - b from hd); omega
        simp only [hd, ↓reduceIte, Hiss.emod, goose_int_toInt_i32, ha_ne, beq_iff_eq,
          bind, Except.bind, pure, Except.pure, Except.ok.injEq]
        have hrem_lo : 0 ≤ Int.emod (idx - b).toInt a.toInt := Int.emod_nonneg _ ha_ne
        have hrem_hi : Int.emod (idx - b).toInt a.toInt < a.toInt := Int.emod_lt_of_pos _ hap_i
        have hrem_to : (GooseInt.ofIntWrap (Int.emod (idx - b).toInt a.toInt) : Int32).toInt =
            Int.emod (idx - b).toInt a.toInt :=
          int32_toInt_of_range (by omega) (by omega)
        constructor
        · intro hz
          have heq0 : Int.emod (idx.toInt - b.toInt) a.toInt = 0 := by
            have := congrArg Int32.toInt hz
            rw [hrem_to, hzero_i, hdiff_to] at this
            exact this
          refine ⟨((idx.toInt - b.toInt) / a.toInt).toNat, ?_⟩
          have hq_nn : 0 ≤ (idx.toInt - b.toInt) / a.toInt := Int.ediv_nonneg hd_i (by omega)
          have hmul : a.toInt * ((idx.toInt - b.toInt) / a.toInt) = idx.toInt - b.toInt := by
            have hdm := Int.mul_ediv_add_emod (idx.toInt - b.toInt) a.toInt
            have heq0' : (idx.toInt - b.toInt) % a.toInt = 0 := heq0
            rw [heq0', Int.add_zero] at hdm
            exact hdm
          rw [Int.toNat_of_nonneg hq_nn, hmul]
          omega
        · intro ⟨n, hn⟩
          have heq0 : Int.emod (idx - b).toInt a.toInt = 0 := by
            rw [hdiff_to, show idx.toInt - b.toInt = a.toInt * (n : Int) by omega]
            exact Int.mul_emod_right a.toInt (n : Int)
          apply Int32.toBitVec_inj.mp
          apply BitVec.eq_of_toInt_eq
          change (GooseInt.ofIntWrap (Int.emod (idx - b).toInt a.toInt) : Int32).toInt = (0 : Int32).toInt
          rw [hrem_to, hzero_i, heq0]
      · have hd_i : idx.toInt - b.toInt < 0 := by
          have hnot : ¬ (0 ≤ idx.toInt - b.toInt) := fun hh =>
            hd (Int32.le_iff_toInt_le.mpr (by omega))
          omega
        simp only [hd, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Bool.false_eq_true, false_iff]
        intro ⟨n, hn⟩
        have : 0 ≤ a.toInt * (n : Int) := Int.mul_nonneg (by omega) (by omega)
        omega
    · have han_i : a.toInt < 0 := by
        have hnot : ¬ (0 < a.toInt) := fun hh =>
          hap (Int32.lt_iff_toInt_lt.mpr (by omega))
        omega
      have hna_to : (-a).toInt = -a.toInt := int32_neg_toInt_exact a ha_lo
      have hna_pos : 0 < (-a).toInt := by omega
      have hna_ne : (-a).toInt ≠ 0 := by omega
      simp only [hap, ↓reduceIte]
      by_cases hd : idx - b <= 0
      · have hd_i : idx.toInt - b.toInt ≤ 0 := by
          have := Int32.le_iff_toInt_le.mp (show idx - b ≤ (0 : Int32) from hd); omega
        simp only [hd, ↓reduceIte, Hiss.emod, goose_int_toInt_i32, hna_ne, beq_iff_eq,
          bind, Except.bind, pure, Except.pure, Except.ok.injEq]
        have hrem_lo : 0 ≤ Int.emod (-(idx - b)).toInt (-a).toInt := Int.emod_nonneg _ hna_ne
        have hrem_hi : Int.emod (-(idx - b)).toInt (-a).toInt < (-a).toInt :=
          Int.emod_lt_of_pos _ hna_pos
        have hrem_to : (GooseInt.ofIntWrap (Int.emod (-(idx - b)).toInt (-a).toInt) : Int32).toInt =
            Int.emod (-(idx - b)).toInt (-a).toInt :=
          int32_toInt_of_range (by omega) (by omega)
        constructor
        · intro hz
          have heq0 : Int.emod (-(idx.toInt - b.toInt)) (-a.toInt) = 0 := by
            have := congrArg Int32.toInt hz
            rw [hrem_to, hzero_i, hneg_diff_to, hna_to] at this
            exact this
          refine ⟨((-(idx.toInt - b.toInt)) / (-a.toInt)).toNat, ?_⟩
          have hq_nn : 0 ≤ (-(idx.toInt - b.toInt)) / (-a.toInt) :=
            Int.ediv_nonneg (by omega) (by omega)
          have hmul : (-a.toInt) * ((-(idx.toInt - b.toInt)) / (-a.toInt)) = -(idx.toInt - b.toInt) := by
            have hdm := Int.mul_ediv_add_emod (-(idx.toInt - b.toInt)) (-a.toInt)
            have heq0' : (-(idx.toInt - b.toInt)) % (-a.toInt) = 0 := heq0
            rw [heq0', Int.add_zero] at hdm
            exact hdm
          rw [Int.toNat_of_nonneg hq_nn]
          rw [Int.neg_mul] at hmul
          omega
        · intro ⟨n, hn⟩
          have heq0 : Int.emod (-(idx - b)).toInt (-a).toInt = 0 := by
            have hlin : -(idx.toInt - b.toInt) = (-a.toInt) * (n : Int) := by
              rw [Int.neg_mul]; omega
            rw [hneg_diff_to, hna_to, hlin]
            exact Int.mul_emod_right (-a.toInt) (n : Int)
          apply Int32.toBitVec_inj.mp
          apply BitVec.eq_of_toInt_eq
          change (GooseInt.ofIntWrap (Int.emod (-(idx - b)).toInt (-a).toInt) : Int32).toInt = (0 : Int32).toInt
          rw [hrem_to, hzero_i, heq0]
      · have hd_i : 0 < idx.toInt - b.toInt := by
          have hnot : ¬ (idx.toInt - b.toInt ≤ 0) := fun hh =>
            hd (Int32.le_iff_toInt_le.mpr (by omega))
          omega
        simp only [hd, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Bool.false_eq_true, false_iff]
        intro ⟨n, hn⟩
        have : a.toInt * (n : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega

end HissAnserProofs.SelectorProps
