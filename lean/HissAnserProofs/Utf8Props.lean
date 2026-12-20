-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Formal proofs over `HissAnserProofs.Gen.Utf8` (translated from anser/dom/utf8.goose).
import Std.Tactic.BVDecide
import HissAnserProofs.Gen.Utf8

namespace HissAnserProofs.Utf8Props

open Hiss
open HissAnserProofs.Gen.Utf8

-- Concrete ground-truth checks (matching WHATWG Encoding Standard).
#guard ascii_lower_byte 65 == 97
#guard ascii_lower_byte 97 == 97
#guard ascii_lower_byte 0xC3 == 0xC3
#guard hex_digit_val 48 == 0
#guard hex_digit_val 102 == 15
#guard hex_digit_val 70 == 15
#guard hex_digit_val 120 == 0
#guard decode_utf8 #[0x41] 0 == .ok (0x41, true, 1)
#guard decode_utf8 #[0xC3, 0x28] 0 == .ok (0xFFFD, false, 1)
#guard decode_utf8 #[0xE2, 0x82, 0xAC] 0 == .ok (0x20AC, true, 3)
#guard decode_utf8 #[0xF0, 0x9F, 0x98, 0x80] 0 == .ok (0x1F600, true, 4)
#guard decode_utf8 #[0xED, 0xA0, 0x80] 0 == .ok (0xFFFD, false, 1)
#guard decode_utf8 #[0xE2, 0x82] 0 == .ok (0xFFFD, false, 2)
#guard decode_utf8 #[] 0 == .ok (0xFFFD, false, 0)
#guard append_utf8 #[] 0x20AC == #[0xE2, 0x82, 0xAC]
#guard append_utf8 #[] 0x1F600 == #[0xF0, 0x9F, 0x98, 0x80]
#guard append_utf8 #[] 0xD800 == #[0xEF, 0xBF, 0xBD]
#guard ascii_eq_ignore_case #[65, 98, 67] #[97, 66, 99] == .ok true
#guard ascii_eq_ignore_case #[65, 98] #[97, 66, 99] == .ok false

theorem ascii_lower_byte_idempotent (b : UInt8) :
    ascii_lower_byte (ascii_lower_byte b) = ascii_lower_byte b := by
  simp only [ascii_lower_byte, Id.run, pure, Pure.pure]
  repeat' split
  all_goals try apply UInt8.eq_of_toBitVec_eq
  all_goals bv_decide

theorem ascii_lower_byte_non_ascii (b : UInt8) (h : b >= 128) :
    ascii_lower_byte b = b := by
  simp only [ascii_lower_byte, Id.run, pure, Pure.pure]
  split <;> bv_decide

theorem ascii_lower_byte_preserves_alpha (b : UInt8) :
    is_ascii_alpha (ascii_lower_byte b) = is_ascii_alpha b := by
  simp only [is_ascii_alpha, ascii_lower_byte, Id.run, pure, Pure.pure]
  split <;> bv_decide

theorem is_ascii_alnum_spec (b : UInt8) :
    is_ascii_alnum b = (is_ascii_alpha b || is_ascii_digit b) := by
  rfl

theorem hex_digit_val_lt_16 (b : UInt8) :
    hex_digit_val b < 16 := by
  simp only [hex_digit_val, cast_u8_u32_eq, Id.run, pure, Pure.pure]
  repeat' split
  all_goals bv_decide

theorem hex_digit_val_zero_of_not_hex (b : UInt8) (h : is_ascii_hex_digit b = false) :
    hex_digit_val b = 0 := by
  simp only [hex_digit_val, is_ascii_hex_digit, is_ascii_digit, cast_u8_u32_eq, Id.run, pure, Pure.pure] at *
  repeat' split
  all_goals bv_decide

theorem ascii_eq_ignore_case_len_mismatch (a b : Array UInt8) (h : a.size ≠ b.size)
    (ha : a.size < 2 ^ 63) (hb : b.size < 2 ^ 63) :
    ascii_eq_ignore_case a b = .ok false := by
  unfold ascii_eq_ignore_case Hiss.len
  have hne : (Int64.ofNat a.size == Int64.ofNat b.size) = false := by
    apply beq_false_of_ne
    intro heq
    have := congrArg Int64.toInt heq
    rw [int64_toInt_ofNat_lt ha, int64_toInt_ofNat_lt hb] at this
    omega
  simp [hne, pure, Except.pure]

theorem decode_utf8_empty (data : Array UInt8) (pos : Int64)
    (h : pos.toInt < 0 ∨ data.size ≤ pos.toInt.toNat) (hsz : data.size < 2 ^ 63) :
    decode_utf8 data pos = .ok (UTF8_REPLACEMENT, false, pos) := by
  unfold decode_utf8 Hiss.len
  have hcond : ¬ (pos >= 0 && pos < Int64.ofNat data.size) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    intro ⟨h0, h1⟩
    have h0' : (0 : Int) ≤ pos.toInt := by
      have : (0 : Int64).toInt ≤ pos.toInt := Int64.le_iff_toInt_le.mp h0
      have hz : (0 : Int64).toInt = 0 := by decide
      omega
    have h1' : pos.toInt < (data.size : Int) := by
      have := Int64.lt_iff_toInt_lt.mp h1
      rwa [int64_toInt_ofNat_lt hsz] at this
    omega
  simp [hcond, pure, Except.pure]

/-- `decode_utf8` always advances `pos` by 1..4 bytes and never returns `.error .outOfBounds`
when called with a valid in-range index (assuming no `Int64` overflow on `pos + 4`). -/
theorem decode_utf8_advances (data : Array UInt8) (pos : Int64)
    (hlo : 0 ≤ pos.toInt) (hhi : pos.toInt.toNat < data.size)
    (hmax : pos.toInt + 4 < 2 ^ 63) (hsz : data.size < 2 ^ 63) :
    ∃ cp ok pos',
      decode_utf8 data pos = .ok (cp, ok, pos') ∧
      pos.toInt < pos'.toInt ∧
      pos'.toInt ≤ data.size := by
  have hlen : (Hiss.len data).toInt = (data.size : Int) := int64_toInt_ofNat_lt hsz
  have hpos_ge : pos >= 0 := by
    have hz : (0 : Int64).toInt = 0 := by decide
    change (0 : Int64) ≤ pos
    exact Int64.le_iff_toInt_le.mpr (by omega)
  have hpos_lt : pos < Hiss.len data :=
    Int64.lt_iff_toInt_lt.mpr (by omega)
  have hadd : ∀ (k : Nat), k ≤ 4 → (pos + Int64.ofNat k).toInt = pos.toInt + k := by
    intro k hk
    have hk_to : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat_lt (by omega)
    rw [Int64.toInt_add, hk_to]
    unfold Int.bmod
    have hmod : (pos.toInt + k) % (Int64.size : Int) = pos.toInt + k :=
      Int.emod_eq_of_lt (by omega) (by change pos.toInt + k < 2 ^ 64; omega)
    dsimp only
    rw [hmod]
    have hhalf : pos.toInt + k < (Int64.size + 1) / 2 := by change pos.toInt + k < (2 ^ 64 + 1) / 2; omega
    split <;> omega
  have h1 : (pos + 1).toInt = pos.toInt + 1 := by simpa using hadd 1 (by omega)
  have h2 : (pos + 2).toInt = pos.toInt + 2 := by simpa using hadd 2 (by omega)
  have h3 : (pos + 3).toInt = pos.toInt + 3 := by simpa using hadd 3 (by omega)
  have h4 : (pos + 4).toInt = pos.toInt + 4 := by simpa using hadd 4 (by omega)
  unfold decode_utf8
  simp only [hpos_ge, hpos_lt, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds data pos hlo hhi]
  simp only [bind, Except.bind, pure, Except.pure]
  generalize data[pos.toInt.toNat] = b0
  by_cases hc1 : b0 < 0x80
  · refine ⟨Hiss.cast b0, true, pos + 1, by simp only [hc1, ↓reduceIte], by omega, by omega⟩
  rw [ite_eq_right hc1]
  by_cases hc2 : (b0 >= 0xC2 && b0 <= 0xDF) = true
  · simp only [hc2, ↓reduceIte]
    by_cases hb1 : pos.toInt + 1 < data.size
    · have h1lt : pos + 1 < Hiss.len data := Int64.lt_iff_toInt_lt.mpr (by omega)
      simp only [h1lt, ↓reduceIte]
      rw [Hiss.get_of_bounds data (pos + 1) (by omega) (by omega)]
      dsimp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      by_cases hk : is_cont_byte data[(pos + 1).toInt.toNat] = true
      · refine ⟨_, true, pos + 2, by rw [ite_eq_left hk], by omega, by omega⟩
      · refine ⟨UTF8_REPLACEMENT, false, pos + 1, by rw [ite_eq_right hk], by omega, by omega⟩
    · have h1ge : ¬ (pos + 1 < Hiss.len data) := by intro hh; have := Int64.lt_iff_toInt_lt.mp hh; omega
      refine ⟨UTF8_REPLACEMENT, false, pos + 1, by simp only [h1ge, Bool.false_eq_true, ↓reduceIte], by omega, by omega⟩
  simp only [hc2, Bool.false_eq_true, ↓reduceIte]
  by_cases hc3 : (b0 >= 0xE0 && b0 <= 0xEF) = true
  · simp only [hc3, ↓reduceIte]
    by_cases hb1 : pos.toInt + 1 < data.size
    · have h1lt : ¬ (pos + 1 >= Hiss.len data) := by intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
      simp only [h1lt, ↓reduceIte]
      rw [Hiss.get_of_bounds data (pos + 1) (by omega) (by omega)]
      dsimp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      let b1 := data[(pos + 1).toInt.toNat]
      let lo : UInt8 := if b0 == 0xE0 then 0xA0 else 0x80
      let hi : UInt8 := if b0 == 0xED then 0x9F else 0xBF
      cases hlt : decide (b1 < lo)
      · cases hgt : decide (b1 > hi)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hb2 : pos.toInt + 2 < data.size
          · have h2lt : ¬ (pos + 2 >= Hiss.len data) := by intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
            simp only [h2lt, ↓reduceIte]
            rw [Hiss.get_of_bounds data (pos + 2) (by omega) (by omega)]
            dsimp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
            cases hk2 : is_cont_byte data[(pos + 2).toInt.toNat]
            · refine ⟨UTF8_REPLACEMENT, false, pos + 2, by simp only [Bool.not_false, ↓reduceIte], by omega, by omega⟩
            · refine ⟨_, true, pos + 3, by simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl, by omega, by omega⟩
          · have h2ge : pos + 2 >= Hiss.len data := by
              change Hiss.len data ≤ pos + 2; exact Int64.le_iff_toInt_le.mpr (by omega)
            refine ⟨UTF8_REPLACEMENT, false, pos + 2, by rw [ite_eq_left h2ge], by omega, by omega⟩
        · refine ⟨UTF8_REPLACEMENT, false, pos + 1, by simp only [Bool.false_eq_true, ↓reduceIte], by omega, by omega⟩
      · refine ⟨UTF8_REPLACEMENT, false, pos + 1, by simp only [↓reduceIte], by omega, by omega⟩
    · have h1ge : pos + 1 >= Hiss.len data := by
        change Hiss.len data ≤ pos + 1; exact Int64.le_iff_toInt_le.mpr (by omega)
      refine ⟨UTF8_REPLACEMENT, false, pos + 1, by rw [ite_eq_left h1ge], by omega, by omega⟩
  simp only [hc3, Bool.false_eq_true, ↓reduceIte]
  by_cases hc4 : (b0 >= 0xF0 && b0 <= 0xF4) = true
  · simp only [hc4, ↓reduceIte]
    by_cases hb1 : pos.toInt + 1 < data.size
    · have h1lt : ¬ (pos + 1 >= Hiss.len data) := by intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
      simp only [h1lt, ↓reduceIte]
      rw [Hiss.get_of_bounds data (pos + 1) (by omega) (by omega)]
      dsimp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      let b1 := data[(pos + 1).toInt.toNat]
      let lo : UInt8 := if b0 == 0xF0 then 0x90 else 0x80
      let hi : UInt8 := if b0 == 0xF4 then 0x8F else 0xBF
      cases hlt : decide (b1 < lo)
      · cases hgt : decide (b1 > hi)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hb2 : pos.toInt + 2 < data.size
          · have h2lt : ¬ (pos + 2 >= Hiss.len data) := by intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
            simp only [h2lt, ↓reduceIte]
            rw [Hiss.get_of_bounds data (pos + 2) (by omega) (by omega)]
            dsimp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
            cases hk2 : is_cont_byte data[(pos + 2).toInt.toNat]
            · refine ⟨UTF8_REPLACEMENT, false, pos + 2, by simp only [Bool.not_false, ↓reduceIte], by omega, by omega⟩
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hb3 : pos.toInt + 3 < data.size
              · have h3lt : ¬ (pos + 3 >= Hiss.len data) := by intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
                simp only [h3lt, ↓reduceIte]
                rw [Hiss.get_of_bounds data (pos + 3) (by omega) (by omega)]
                dsimp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
                cases hk3 : is_cont_byte data[(pos + 3).toInt.toNat]
                · refine ⟨UTF8_REPLACEMENT, false, pos + 3, by simp only [Bool.not_false, ↓reduceIte], by omega, by omega⟩
                · refine ⟨_, true, pos + 4, by simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl, by omega, by omega⟩
              · have h3ge : pos + 3 >= Hiss.len data := by
                  change Hiss.len data ≤ pos + 3; exact Int64.le_iff_toInt_le.mpr (by omega)
                refine ⟨UTF8_REPLACEMENT, false, pos + 3, by rw [ite_eq_left h3ge], by omega, by omega⟩
          · have h2ge : pos + 2 >= Hiss.len data := by
              change Hiss.len data ≤ pos + 2; exact Int64.le_iff_toInt_le.mpr (by omega)
            refine ⟨UTF8_REPLACEMENT, false, pos + 2, by rw [ite_eq_left h2ge], by omega, by omega⟩
        · refine ⟨UTF8_REPLACEMENT, false, pos + 1, by simp only [Bool.false_eq_true, ↓reduceIte], by omega, by omega⟩
      · refine ⟨UTF8_REPLACEMENT, false, pos + 1, by simp only [↓reduceIte], by omega, by omega⟩
    · have h1ge : pos + 1 >= Hiss.len data := by
        change Hiss.len data ≤ pos + 1; exact Int64.le_iff_toInt_le.mpr (by omega)
      refine ⟨UTF8_REPLACEMENT, false, pos + 1, by rw [ite_eq_left h1ge], by omega, by omega⟩
  · refine ⟨UTF8_REPLACEMENT, false, pos + 1, by rw [ite_eq_right hc4], by omega, by omega⟩

private theorem decode_utf8_1 (b0 : UInt8) (h : b0 < 0x80) :
    decode_utf8 #[b0] 0 = .ok ((Hiss.cast b0 : UInt32), true, 1) := by
  simp [decode_utf8, Hiss.len, Hiss.get, h, pure, Except.pure, bind, Except.bind]

private theorem decode_utf8_2 (b0 b1 : UInt8)
    (h0 : b0 >= 0xC2 && b0 <= 0xDF) (h1 : is_cont_byte b1 = true) :
    decode_utf8 #[b0, b1] 0 =
      .ok ((Hiss.shl (Hiss.cast (b0 &&& 0x1F) : UInt32) 6) ||| (Hiss.cast (b1 &&& 0x3F) : UInt32), true, 2) := by
  have hlt : ¬ (b0 < 0x80) := by bv_decide
  simp [decode_utf8, Hiss.len, Hiss.get, hlt, h0, h1, pure, Except.pure, bind, Except.bind]

private theorem decode_utf8_3 (b0 b1 b2 : UInt8)
    (h0 : b0 >= 0xE0 && b0 <= 0xEF)
    (h1lo : ¬ (b1 < (if b0 == 0xE0 then 0xA0 else 0x80)))
    (h1hi : ¬ (b1 > (if b0 == 0xED then 0x9F else 0xBF)))
    (h2 : is_cont_byte b2 = true) :
    decode_utf8 #[b0, b1, b2] 0 =
      .ok (((Hiss.shl (Hiss.cast (b0 &&& 0x0F) : UInt32) 12) |||
            (Hiss.shl (Hiss.cast (b1 &&& 0x3F) : UInt32) 6)) |||
            (Hiss.cast (b2 &&& 0x3F) : UInt32), true, 3) := by
  have hlt : ¬ (b0 < 0x80) := by bv_decide
  have hnot2 : (b0 >= 0xC2 && b0 <= 0xDF) = false := by bv_decide
  simp only [beq_iff_eq] at h1lo h1hi
  simp [decode_utf8, Hiss.len, Hiss.get, hlt, hnot2, h0, h2,
    pure, Except.pure, bind, Except.bind, beq_iff_eq]
  rw [ite_eq_right h1lo, ite_eq_right (show ¬ ((if b0 = 237 then 159 else 191) < b1) from h1hi)]

private theorem decode_utf8_4 (b0 b1 b2 b3 : UInt8)
    (h0 : b0 >= 0xF0 && b0 <= 0xF4)
    (h1lo : ¬ (b1 < (if b0 == 0xF0 then 0x90 else 0x80)))
    (h1hi : ¬ (b1 > (if b0 == 0xF4 then 0x8F else 0xBF)))
    (h2 : is_cont_byte b2 = true)
    (h3 : is_cont_byte b3 = true) :
    decode_utf8 #[b0, b1, b2, b3] 0 =
      .ok ((((Hiss.shl (Hiss.cast (b0 &&& 0x07) : UInt32) 18) |||
            (Hiss.shl (Hiss.cast (b1 &&& 0x3F) : UInt32) 12)) |||
            (Hiss.shl (Hiss.cast (b2 &&& 0x3F) : UInt32) 6)) |||
            (Hiss.cast (b3 &&& 0x3F) : UInt32), true, 4) := by
  have hlt : ¬ (b0 < 0x80) := by bv_decide
  have hnot2 : (b0 >= 0xC2 && b0 <= 0xDF) = false := by bv_decide
  have hnot3 : (b0 >= 0xE0 && b0 <= 0xEF) = false := by bv_decide
  simp only [beq_iff_eq] at h1lo h1hi
  simp [decode_utf8, Hiss.len, Hiss.get, hlt, hnot2, hnot3, h0, h2, h3,
    pure, Except.pure, bind, Except.bind, beq_iff_eq]
  rw [ite_eq_right h1lo, ite_eq_right (show ¬ ((if b0 = 244 then 143 else 191) < b1) from h1hi)]

/-- Every valid Unicode scalar value round-trips cleanly through `append_utf8` and `decode_utf8`. -/
theorem append_decode_roundtrip (cp : UInt32)
    (hmax : cp ≤ 0x10FFFF) (hsurr : cp < 0xD800 ∨ cp > 0xDFFF) :
    decode_utf8 (append_utf8 #[] cp) 0 =
      .ok (cp, true, Hiss.len (append_utf8 #[] cp)) := by
  have h1 : cp < 0x80 ∨ (0x80 ≤ cp ∧ cp < 0x800) ∨ (0x800 ≤ cp ∧ cp < 0x10000) ∨ (0x10000 ≤ cp ∧ cp ≤ 0x10FFFF) := by
    bv_decide
  have hnot_bad : (decide (cp > 0x10FFFF) || (decide (cp ≥ 0xD800) && decide (cp ≤ 0xDFFF))) = false := by
    bv_decide
  have hc6 : UInt32.ofNat (6 % 32) = 6 := by decide
  have hc12 : UInt32.ofNat (12 % 32) = 12 := by decide
  have hc18 : UInt32.ofNat (18 % 32) = 18 := by decide
  rcases h1 with h | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · have happ : append_utf8 #[] cp = #[(Hiss.cast cp : UInt8)] := by
      simp [append_utf8, hnot_bad, h]
    rw [happ, decode_utf8_1 _ (by simp only [cast_u32_u8_eq, UInt8.lt_iff_toBitVec_lt]; bv_decide)]
    simp only [Hiss.len, List.size_toArray, List.length_cons, List.length_nil,
      cast_u8_u32_eq, cast_u32_u8_eq]
    have hval : (UInt32.ofBitVec ((UInt8.ofBitVec (cp.toBitVec.setWidth 8)).toBitVec.setWidth 32)) = cp := by
      apply UInt32.eq_of_toBitVec_eq; bv_decide
    rw [hval]; rfl
  · have hge80 : ¬ (cp < 0x80) := by bv_decide
    let b0 : UInt8 := Hiss.cast (0xC0 ||| Hiss.shr cp 6)
    let b1 : UInt8 := Hiss.cast (0x80 ||| (cp &&& 0x3F))
    have happ : append_utf8 #[] cp = #[b0, b1] := by
      simp [append_utf8, hnot_bad, hge80, hhi, b0, b1]
    rw [happ, decode_utf8_2 b0 b1]
    · simp only [Hiss.len, List.size_toArray, List.length_cons, List.length_nil]
      congr 1; congr 1
      apply UInt32.eq_of_toBitVec_eq
      simp only [b0, b1, cast_u32_u8_eq, cast_u8_u32_eq, shl_u32_nat_eq, shr_u32_nat_eq, hc6]
      bv_decide
    · simp only [b0, cast_u32_u8_eq, shr_u32_nat_eq, hc6]; bv_decide
    · simp only [b1, is_cont_byte, Id.run, pure, Pure.pure, cast_u32_u8_eq]; bv_decide
  · have hge80 : ¬ (cp < 0x80) := by bv_decide
    have hge800 : ¬ (cp < 0x800) := by bv_decide
    let b0 : UInt8 := Hiss.cast (0xE0 ||| Hiss.shr cp 12)
    let b1 : UInt8 := Hiss.cast (0x80 ||| ((Hiss.shr cp 6) &&& 0x3F))
    let b2 : UInt8 := Hiss.cast (0x80 ||| (cp &&& 0x3F))
    have happ : append_utf8 #[] cp = #[b0, b1, b2] := by
      simp [append_utf8, hnot_bad, hge80, hge800, hhi, b0, b1, b2]
    rw [happ, decode_utf8_3 b0 b1 b2]
    · simp only [Hiss.len, List.size_toArray, List.length_cons, List.length_nil]
      congr 1; congr 1
      apply UInt32.eq_of_toBitVec_eq
      simp only [b0, b1, b2, cast_u32_u8_eq, cast_u8_u32_eq, shl_u32_nat_eq, shr_u32_nat_eq, hc6, hc12]
      bv_decide
    · simp only [b0, cast_u32_u8_eq, shr_u32_nat_eq, hc12]; bv_decide
    · simp only [b0, b1, cast_u32_u8_eq, shr_u32_nat_eq, hc6, hc12]; split <;> bv_decide
    · simp only [b0, b1, cast_u32_u8_eq, shr_u32_nat_eq, hc6, hc12]; split <;> bv_decide
    · simp only [b2, is_cont_byte, Id.run, pure, Pure.pure, cast_u32_u8_eq]; bv_decide
  · have hge80 : ¬ (cp < 0x80) := by bv_decide
    have hge800 : ¬ (cp < 0x800) := by bv_decide
    have hge10000 : ¬ (cp < 0x10000) := by bv_decide
    let b0 : UInt8 := Hiss.cast (0xF0 ||| Hiss.shr cp 18)
    let b1 : UInt8 := Hiss.cast (0x80 ||| ((Hiss.shr cp 12) &&& 0x3F))
    let b2 : UInt8 := Hiss.cast (0x80 ||| ((Hiss.shr cp 6) &&& 0x3F))
    let b3 : UInt8 := Hiss.cast (0x80 ||| (cp &&& 0x3F))
    have happ : append_utf8 #[] cp = #[b0, b1, b2, b3] := by
      simp [append_utf8, hnot_bad, hge80, hge800, hge10000, b0, b1, b2, b3]
    rw [happ, decode_utf8_4 b0 b1 b2 b3]
    · simp only [Hiss.len, List.size_toArray, List.length_cons, List.length_nil]
      congr 1; congr 1
      apply UInt32.eq_of_toBitVec_eq
      simp only [b0, b1, b2, b3, cast_u32_u8_eq, cast_u8_u32_eq, shl_u32_nat_eq, shr_u32_nat_eq, hc6, hc12, hc18]
      bv_decide
    · simp only [b0, cast_u32_u8_eq, shr_u32_nat_eq, hc18]; bv_decide
    · simp only [b0, b1, cast_u32_u8_eq, shr_u32_nat_eq, hc12, hc18]; split <;> bv_decide
    · simp only [b0, b1, cast_u32_u8_eq, shr_u32_nat_eq, hc12, hc18]; split <;> bv_decide
    · simp only [b2, is_cont_byte, Id.run, pure, Pure.pure, cast_u32_u8_eq, shr_u32_nat_eq, hc6]; bv_decide
    · simp only [b3, is_cont_byte, Id.run, pure, Pure.pure, cast_u32_u8_eq]; bv_decide

end HissAnserProofs.Utf8Props
