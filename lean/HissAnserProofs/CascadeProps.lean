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

-- Boundary/corner checks for `calc_cascade_band` (`la = 0`, `lb = 0xFFFFFFFE`).
theorem cascade_band_corners :
    calc_cascade_band .Author 0 false false = (1, 0) ∧
    calc_cascade_band .Author 0xFFFFFFFE false false = (1, 0xFFFFFFFE) ∧
    calc_cascade_band .Author 0xFFFFFFFE true false = (5, 1) ∧
    calc_cascade_band .Author 0 true false = (5, 0xFFFFFFFF) ∧
    bandLt (calc_cascade_band .Author 0 false false)
           (calc_cascade_band .Author 0xFFFFFFFE false false) = true ∧
    bandLt (calc_cascade_band .Author 0xFFFFFFFE false false)
           (calc_cascade_band .Author LAYER_UNLAYERED false false) = true ∧
    bandLt (calc_cascade_band .Author LAYER_UNLAYERED true false)
           (calc_cascade_band .Author 0xFFFFFFFE true false) = true ∧
    bandLt (calc_cascade_band .Author 0xFFFFFFFE true false)
           (calc_cascade_band .Author 0 true false) = true ∧
    bandLt (calc_cascade_band .Author 0 true false)
           (calc_cascade_band .Author 0 true true) = true := by
  decide

theorem cascade_band_inline_ignores_origin_layer
    (origin : CssOrigin) (layer_id : UInt32) (important : Bool) :
    calc_cascade_band origin layer_id important true =
      (if important then (6, 0) else (3, 0)) := by
  cases important <;> rfl

theorem cascade_band_ua_ignores_layer (layer_id : UInt32) (important : Bool) :
    calc_cascade_band .UserAgent layer_id important false =
      (if important then (7, 0) else (0, 0)) := by
  cases important <;> rfl

-- `MatchedDecl` key-packing bijections and order preservation
-- (matching `anser/css/rule_index.goose:755-769`).
def packBandLayer (band : UInt8) (lkey : UInt32) : UInt64 :=
  Hiss.shl (Hiss.cast band : UInt64) 32 ||| (Hiss.cast lkey : UInt64)

def unpackBandLayer (k : UInt64) : UInt8 × UInt32 :=
  ((Hiss.cast (Hiss.shr k 32) : UInt8), (Hiss.cast k : UInt32))

def packSpecKey (id class_attr tag : UInt16) : UInt64 :=
  (Hiss.shl (Hiss.cast id : UInt64) 32 ||| Hiss.shl (Hiss.cast class_attr : UInt64) 16) |||
    (Hiss.cast tag : UInt64)

def unpackSpecKey (k : UInt64) : UInt16 × UInt16 × UInt16 :=
  ((Hiss.cast (Hiss.shr k 32) : UInt16),
   (Hiss.cast (Hiss.shr k 16) : UInt16),
   (Hiss.cast k : UInt16))

def packOrdKey (order di : UInt32) : UInt64 :=
  Hiss.shl (Hiss.cast order : UInt64) 32 ||| (Hiss.cast di : UInt64)

def unpackOrdKey (k : UInt64) : UInt32 × UInt32 :=
  ((Hiss.cast (Hiss.shr k 32) : UInt32), (Hiss.cast k : UInt32))

theorem unpack_packBandLayer (band : UInt8) (lkey : UInt32) :
    unpackBandLayer (packBandLayer band lkey) = (band, lkey) := by
  have hc32 : UInt64.ofNat (32 % 64) = 32 := rfl
  apply Prod.ext
  · apply UInt8.eq_of_toBitVec_eq
    simp only [unpackBandLayer, packBandLayer, cast_u64_u8_eq, cast_u8_u64_eq,
      cast_u32_u64_eq, shl_u64_nat_eq, shr_u64_nat_eq, hc32]
    bv_decide
  · apply UInt32.eq_of_toBitVec_eq
    simp only [unpackBandLayer, packBandLayer, cast_u64_u32_eq, cast_u8_u64_eq,
      cast_u32_u64_eq, shl_u64_nat_eq, hc32]
    bv_decide

theorem packBandLayer_injective {x1 x2 : UInt8} {y1 y2 : UInt32}
    (h : packBandLayer x1 y1 = packBandLayer x2 y2) :
    x1 = x2 ∧ y1 = y2 := by
  have := congrArg unpackBandLayer h
  rw [unpack_packBandLayer, unpack_packBandLayer] at this
  exact Prod.mk.inj this

theorem packBandLayer_lt_eq (x y : UInt8 × UInt32) :
    decide (packBandLayer x.1 x.2 < packBandLayer y.1 y.2) = bandLt x y := by
  have hc32 : UInt64.ofNat (32 % 64) = 32 := rfl
  rcases x with ⟨b1, l1⟩
  rcases y with ⟨b2, l2⟩
  simp only [packBandLayer, bandLt, cast_u8_u64_eq, cast_u32_u64_eq, shl_u64_nat_eq, hc32]
  by_cases h : b1 = b2
  · subst h
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    bv_decide
  · have hb : (b1 != b2) = true := bne_iff_ne.mpr h
    simp only [hb, ↓reduceIte]
    bv_decide

theorem unpack_packSpecKey (id class_attr tag : UInt16) :
    unpackSpecKey (packSpecKey id class_attr tag) = (id, class_attr, tag) := by
  have hc16 : UInt64.ofNat (16 % 64) = 16 := rfl
  have hc32 : UInt64.ofNat (32 % 64) = 32 := rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply UInt16.eq_of_toBitVec_eq
    simp only [unpackSpecKey, packSpecKey, cast_u64_u16_eq, cast_u16_u64_eq,
      shl_u64_nat_eq, shr_u64_nat_eq, hc16, hc32]
    bv_decide
  · apply UInt16.eq_of_toBitVec_eq
    simp only [unpackSpecKey, packSpecKey, cast_u64_u16_eq, cast_u16_u64_eq,
      shl_u64_nat_eq, shr_u64_nat_eq, hc16, hc32]
    bv_decide
  · apply UInt16.eq_of_toBitVec_eq
    simp only [unpackSpecKey, packSpecKey, cast_u64_u16_eq, cast_u16_u64_eq,
      shl_u64_nat_eq, hc16, hc32]
    bv_decide

theorem packSpecKey_injective {i1 i2 c1 c2 t1 t2 : UInt16}
    (h : packSpecKey i1 c1 t1 = packSpecKey i2 c2 t2) :
    i1 = i2 ∧ c1 = c2 ∧ t1 = t2 := by
  have := congrArg unpackSpecKey h
  rw [unpack_packSpecKey, unpack_packSpecKey] at this
  exact ⟨congrArg Prod.fst this,
         congrArg (fun p => p.2.1) this,
         congrArg (fun p => p.2.2) this⟩

theorem packSpecKey_lt_iff (i1 c1 t1 i2 c2 t2 : UInt16) :
    packSpecKey i1 c1 t1 < packSpecKey i2 c2 t2 ↔
      i1 < i2 ∨ (i1 = i2 ∧ (c1 < c2 ∨ (c1 = c2 ∧ t1 < t2))) := by
  have hc16 : UInt64.ofNat (16 % 64) = 16 := rfl
  have hc32 : UInt64.ofNat (32 % 64) = 32 := rfl
  simp only [packSpecKey, cast_u16_u64_eq, shl_u64_nat_eq, hc16, hc32]
  bv_decide

theorem unpack_packOrdKey (order di : UInt32) :
    unpackOrdKey (packOrdKey order di) = (order, di) := by
  have hc32 : UInt64.ofNat (32 % 64) = 32 := rfl
  apply Prod.ext
  · apply UInt32.eq_of_toBitVec_eq
    simp only [unpackOrdKey, packOrdKey, cast_u64_u32_eq, cast_u32_u64_eq,
      shl_u64_nat_eq, shr_u64_nat_eq, hc32]
    bv_decide
  · apply UInt32.eq_of_toBitVec_eq
    simp only [unpackOrdKey, packOrdKey, cast_u64_u32_eq, cast_u32_u64_eq,
      shl_u64_nat_eq, hc32]
    bv_decide

theorem packOrdKey_injective {o1 o2 d1 d2 : UInt32}
    (h : packOrdKey o1 d1 = packOrdKey o2 d2) :
    o1 = o2 ∧ d1 = d2 := by
  have := congrArg unpackOrdKey h
  rw [unpack_packOrdKey, unpack_packOrdKey] at this
  exact Prod.mk.inj this

theorem packOrdKey_lt_iff (o1 d1 o2 d2 : UInt32) :
    packOrdKey o1 d1 < packOrdKey o2 d2 ↔
      o1 < o2 ∨ (o1 = o2 ∧ d1 < d2) := by
  have hc32 : UInt64.ofNat (32 % 64) = 32 := rfl
  simp only [packOrdKey, cast_u32_u64_eq, shl_u64_nat_eq, hc32]
  bv_decide

-- General loop characterization and ASCII case-insensitivity for `fnv1a_ascii_lower`.
def asciiLower (b : UInt8) : UInt8 :=
  if (b >= 65) && (b <= 90) then b + 32 else b

def fnv1aStep (h : UInt32) (b : UInt8) : UInt32 :=
  (h ^^^ (Hiss.cast (asciiLower b) : UInt32)) * 16777619

private theorem asciiLower_idempotent (b : UInt8) :
    asciiLower (asciiLower b) = asciiLower b := by
  simp only [asciiLower]
  repeat' split
  all_goals try apply UInt8.eq_of_toBitVec_eq
  all_goals bv_decide

private theorem forIn_list_id_foldl {α β : Type} (xs : List α) (init : β) (f : β → α → β) :
    (ForIn.forIn (m := Id) xs init (fun x acc => pure (ForInStep.yield (f acc x)))).run =
      xs.foldl f init := by
  induction xs generalizing init with
  | nil => simp [Id.run, pure, Pure.pure]
  | cons x rest ih =>
    rw [List.forIn_cons]
    exact ih (f init x)

theorem fnv1a_ascii_lower_eq_foldl (s : Array UInt8) :
    fnv1a_ascii_lower s = s.toList.foldl fnv1aStep 2166136261 := by
  unfold fnv1a_ascii_lower
  change (ForIn.forIn (m := Id) s (2166136261 : UInt32)
    (fun b h => pure (ForInStep.yield (fnv1aStep h b)))).run = _
  rw [← Array.forIn_toList]
  exact forIn_list_id_foldl s.toList 2166136261 fnv1aStep

theorem fnv1a_ascii_lower_empty :
    fnv1a_ascii_lower #[] = 2166136261 := by
  rw [fnv1a_ascii_lower_eq_foldl]
  rfl

theorem fnv1a_ascii_lower_push (s : Array UInt8) (b : UInt8) :
    fnv1a_ascii_lower (s.push b) = fnv1aStep (fnv1a_ascii_lower s) b := by
  rw [fnv1a_ascii_lower_eq_foldl, fnv1a_ascii_lower_eq_foldl, Array.toList_push, List.foldl_append]
  rfl

theorem fnv1a_ascii_lower_map_lower (s : Array UInt8) :
    fnv1a_ascii_lower (s.map asciiLower) = fnv1a_ascii_lower s := by
  rw [fnv1a_ascii_lower_eq_foldl, fnv1a_ascii_lower_eq_foldl, Array.toList_map, List.foldl_map]
  have hf : (fun h b => fnv1aStep h (asciiLower b)) = fnv1aStep := by
    funext h b
    simp [fnv1aStep, asciiLower_idempotent]
  exact congrArg (fun f => List.foldl f 2166136261 s.toList) hf

theorem fnv1a_ascii_lower_case_eq (a b : Array UInt8) (hsz : a.size = b.size)
    (h : ∀ (i : Nat) (hi : i < a.size),
      asciiLower a[i] = asciiLower (b[i]'(by omega))) :
    fnv1a_ascii_lower a = fnv1a_ascii_lower b := by
  have hmap : a.map asciiLower = b.map asciiLower := by
    apply Array.ext
    · simp [hsz]
    · intro i h1 h2
      simp only [Array.getElem_map]
      exact h i (by simp at h1; exact h1)
  rw [← fnv1a_ascii_lower_map_lower a, ← fnv1a_ascii_lower_map_lower b, hmap]

end HissAnserProofs.CascadeProps
