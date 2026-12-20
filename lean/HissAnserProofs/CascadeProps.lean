-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Formal proofs over `HissAnserProofs.Gen.Cascade` (translated from anser/css/rule_index.goose).
import Std.Tactic.BVDecide
import HissAnserProofs.Gen.Cascade

namespace HissAnserProofs.CascadeProps

open Hiss
open HissAnserProofs.Gen.Cascade

-- CSS Cascade Level 5 ordering ground-truth checks.
#guard calc_cascade_band .UserAgent 0 false false == (0, 0)
#guard calc_cascade_band .Author 5 false false == (1, 5)
#guard calc_cascade_band .Author LAYER_UNLAYERED false false == (2, 0)
#guard calc_cascade_band .Author 0 false true == (3, 0)
#guard calc_cascade_band .Author LAYER_UNLAYERED true false == (4, 0)
#guard calc_cascade_band .Author 5 true false == (5, 0xFFFFFFFA)
#guard calc_cascade_band .Author 0 true true == (6, 0)
#guard calc_cascade_band .UserAgent 0 true false == (7, 0)
#guard fnv1a_ascii_lower #[68, 73, 86] == fnv1a_ascii_lower #[100, 105, 118]

theorem matched_decl_lt_irrefl (a : MatchedDecl) :
    matched_decl_lt a a = false := by
  unfold matched_decl_lt
  simp

theorem matched_decl_lt_asymm (a b : MatchedDecl) (h : matched_decl_lt a b = true) :
    matched_decl_lt b a = false := by
  cases a; cases b
  simp only [matched_decl_lt, bne_iff_ne, Id.run, pure, Pure.pure] at *
  repeat' (first | split at h | split)
  all_goals simp_all [UInt64.lt_iff_toNat_lt]
  all_goals omega

theorem matched_decl_lt_trans (a b c : MatchedDecl)
    (h1 : matched_decl_lt a b = true) (h2 : matched_decl_lt b c = true) :
    matched_decl_lt a c = true := by
  cases a; cases b; cases c
  simp only [matched_decl_lt, bne_iff_ne, Id.run, pure, Pure.pure] at *
  repeat' (first | split at h1 | split at h2 | split)
  all_goals simp_all [UInt64.lt_iff_toNat_lt]
  all_goals omega

/-- Pairwise strict order on cascade `(band, layer_prio)`. -/
def bandLt (x y : UInt8 × UInt32) : Bool :=
  if x.1 != y.1 then x.1 < y.1 else x.2 < y.2

theorem cascade_band_total_order (la lb : UInt32)
    (hla : la ≠ LAYER_UNLAYERED) (hlb : lb ≠ LAYER_UNLAYERED) (hlt : la < lb) :
    bandLt (calc_cascade_band .UserAgent 0 false false) (calc_cascade_band .Author la false false) = true ∧
    bandLt (calc_cascade_band .Author la false false) (calc_cascade_band .Author lb false false) = true ∧
    bandLt (calc_cascade_band .Author lb false false) (calc_cascade_band .Author LAYER_UNLAYERED false false) = true ∧
    bandLt (calc_cascade_band .Author LAYER_UNLAYERED false false) (calc_cascade_band .Author 0 false true) = true ∧
    bandLt (calc_cascade_band .Author 0 false true) (calc_cascade_band .Author LAYER_UNLAYERED true false) = true ∧
    bandLt (calc_cascade_band .Author LAYER_UNLAYERED true false) (calc_cascade_band .Author lb true false) = true ∧
    bandLt (calc_cascade_band .Author lb true false) (calc_cascade_band .Author la true false) = true ∧
    bandLt (calc_cascade_band .Author la true false) (calc_cascade_band .Author 0 true true) = true ∧
    bandLt (calc_cascade_band .Author 0 true true) (calc_cascade_band .UserAgent 0 true false) = true := by
  unfold LAYER_UNLAYERED at *
  simp [bandLt, calc_cascade_band, hla, hlb, LAYER_UNLAYERED]
  bv_decide

theorem css_bloom_bits_nonzero (h : UInt32) :
    css_bloom_bits h ≠ 0 := by
  simp [css_bloom_bits, shl_u64_u32_eq, shr_u32_nat_eq]
  bv_decide

theorem css_bloom_bits_or_subset (m : UInt64) (h : UInt32) :
    ((m ||| css_bloom_bits h) &&& css_bloom_bits h) = css_bloom_bits h := by
  bv_decide

end HissAnserProofs.CascadeProps
