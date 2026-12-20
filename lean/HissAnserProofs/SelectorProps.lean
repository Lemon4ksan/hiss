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

end HissAnserProofs.SelectorProps
