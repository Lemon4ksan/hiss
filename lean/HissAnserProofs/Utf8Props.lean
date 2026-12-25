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

private theorem int64_toInt_lt (p : Int64) : p.toInt < 2 ^ 63 := by
  have h := BitVec.toInt_lt (x := p.toBitVec)
  simpa only [Int64.toInt, Nat.reduceSub] using h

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

-- Character-class specifications.
theorem is_ascii_whitespace_spec (b : UInt8) :
    is_ascii_whitespace b =
      ((b == 32) || (b == 9) || (b == 10) || (b == 13) || (b == 0x0C)) := by
  rfl

theorem is_ascii_whitespace_iff (b : UInt8) :
    is_ascii_whitespace b = true ↔
      b = 32 ∨ b = 9 ∨ b = 10 ∨ b = 13 ∨ b = 0x0C := by
  simp [is_ascii_whitespace, Id.run, pure, Pure.pure, or_assoc]

theorem is_cont_byte_spec (b : UInt8) :
    is_cont_byte b = (decide (0x80 ≤ b) && decide (b ≤ 0xBF)) := by
  simp only [is_cont_byte, Id.run, pure, Pure.pure]
  bv_decide

theorem is_cont_byte_iff (b : UInt8) :
    is_cont_byte b = true ↔ 0x80 ≤ b ∧ b ≤ 0xBF := by
  rw [is_cont_byte_spec]
  simp

theorem ascii_lower_byte_upper (b : UInt8) (h1 : 65 ≤ b) (h2 : b ≤ 90) :
    ascii_lower_byte b = b + 32 := by
  simp only [ascii_lower_byte, Id.run, pure, Pure.pure]
  have hc : (decide (b ≥ 65) && decide (b ≤ 90)) = true := by bv_decide
  simp [hc]

theorem ascii_lower_byte_of_not_upper (b : UInt8) (h : ¬ (65 ≤ b ∧ b ≤ 90)) :
    ascii_lower_byte b = b := by
  simp only [ascii_lower_byte, Id.run, pure, Pure.pure]
  have hc : (decide (b ≥ 65) && decide (b ≤ 90)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases h1 : 65 ≤ b
    · right; intro h2; exact h ⟨h1, h2⟩
    · left; exact h1
  simp [hc]

theorem ascii_lower_byte_ge_self (b : UInt8) :
    b ≤ ascii_lower_byte b := by
  simp only [ascii_lower_byte, Id.run, pure, Pure.pure]
  split <;> bv_decide

-- General arbitrary-prefix `append_utf8` and `decode_utf8` round-trip.
theorem append_utf8_size_bounds (out : Array UInt8) (cp : UInt32) :
    out.size + 1 ≤ (append_utf8 out cp).size ∧
    (append_utf8 out cp).size ≤ out.size + 4 := by
  unfold append_utf8
  dsimp only [Id.run, pure, Pure.pure]
  repeat' split
  all_goals simp <;> omega

private theorem get_push_at (xs : Array UInt8) (x : UInt8) (i : Nat) (hi : i = xs.size) :
    (xs.push x)[i]'(by simp [hi]) = x := by
  subst hi
  exact Array.getElem_push_eq

private theorem get_push_before (xs : Array UInt8) (x : UInt8) (i : Nat) (hi : i < xs.size) :
    (xs.push x)[i]'(by simp; omega) = xs[i] :=
  Array.getElem_push_lt hi

private theorem append_utf8_eq_of_val (out : Array UInt8) (cp : UInt32) :
    let v : UInt32 :=
      if (cp > 0x10FFFF) || ((cp >= 0xD800) && (cp <= 0xDFFF)) then UTF8_REPLACEMENT else cp
    append_utf8 out cp =
      if v < 0x80 then
        out.push (Hiss.cast v : UInt8)
      else if v < 0x800 then
        (out.push (Hiss.cast (0xC0 ||| Hiss.shr v 6) : UInt8)).push
          (Hiss.cast (0x80 ||| (v &&& 0x3F)) : UInt8)
      else if v < 0x10000 then
        ((out.push (Hiss.cast (0xE0 ||| Hiss.shr v 12) : UInt8)).push
          (Hiss.cast (0x80 ||| ((Hiss.shr v 6) &&& 0x3F)) : UInt8)).push
          (Hiss.cast (0x80 ||| (v &&& 0x3F)) : UInt8)
      else
        (((out.push (Hiss.cast (0xF0 ||| Hiss.shr v 18) : UInt8)).push
          (Hiss.cast (0x80 ||| ((Hiss.shr v 12) &&& 0x3F)) : UInt8)).push
          (Hiss.cast (0x80 ||| ((Hiss.shr v 6) &&& 0x3F)) : UInt8)).push
          (Hiss.cast (0x80 ||| (v &&& 0x3F)) : UInt8) := by
  dsimp only
  unfold append_utf8
  by_cases hbad : ((cp > 0x10FFFF) || ((cp >= 0xD800) && (cp <= 0xDFFF))) = true
  · simp [hbad, UTF8_REPLACEMENT, Id.run, pure, Pure.pure]
  · simp [hbad, Id.run, pure, Pure.pure]

private theorem get_eq_of_arr_eq {a b : Array UInt8} (h : a = b) (i : Nat)
    (ha : i < a.size) (hb : i < b.size) : a[i]'ha = b[i]'hb := by
  subst h; rfl

theorem append_utf8_prefix_eq (out : Array UInt8) (cp : UInt32) (i : Nat) (hi : i < out.size) :
    (append_utf8 out cp)[i]'(by have := (append_utf8_size_bounds out cp).1; omega) = out[i] := by
  have heq := append_utf8_eq_of_val out cp
  dsimp only at heq
  generalize (if (cp > 0x10FFFF) || ((cp >= 0xD800) && (cp <= 0xDFFF)) then UTF8_REPLACEMENT else cp) = v at heq
  by_cases h1 : v < 0x80
  · rw [ite_eq_left h1] at heq
    rw [get_eq_of_arr_eq heq i _ (by simp only [Array.size_push]; omega)]
    simp [Array.getElem_push, hi]
  · rw [ite_eq_right h1] at heq
    by_cases h2 : v < 0x800
    · rw [ite_eq_left h2] at heq
      rw [get_eq_of_arr_eq heq i _ (by simp only [Array.size_push]; omega)]
      simp [Array.getElem_push, Array.size_push, show i < out.size + 1 by omega, hi]
    · rw [ite_eq_right h2] at heq
      by_cases h3 : v < 0x10000
      · rw [ite_eq_left h3] at heq
        rw [get_eq_of_arr_eq heq i _ (by simp only [Array.size_push]; omega)]
        simp [Array.getElem_push, Array.size_push, show i < out.size + 1 by omega,
          show i < out.size + 2 by omega, hi]
      · rw [ite_eq_right h3] at heq
        rw [get_eq_of_arr_eq heq i _ (by simp only [Array.size_push]; omega)]
        simp [Array.getElem_push, Array.size_push, show i < out.size + 1 by omega,
          show i < out.size + 2 by omega, show i < out.size + 3 by omega, hi]

private theorem decode_utf8_1_prefix (out : Array UInt8) (b0 : UInt8)
    (h : b0 < 0x80) (hsz : out.size + 1 < 2 ^ 63) :
    decode_utf8 (out.push b0) (Hiss.len out) =
      .ok ((Hiss.cast b0 : UInt32), true, Hiss.len out + 1) := by
  have hlo : 0 ≤ (Hiss.len out).toInt := by
    rw [Hiss.len, int64_toInt_ofNat_lt (by omega)]; omega
  have hlen_out : (Hiss.len out).toInt = (out.size : Int) :=
    int64_toInt_ofNat_lt (by omega)
  have hlen_arr : (Hiss.len (out.push b0)).toInt = (out.size : Int) + 1 := by
    rw [Hiss.len, Array.size_push, int64_toInt_ofNat_lt (by omega)]; omega
  have hge : Hiss.len out >= 0 := by
    change (0 : Int64) ≤ Hiss.len out
    exact Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
  have hlt : Hiss.len out < Hiss.len (out.push b0) :=
    Int64.lt_iff_toInt_lt.mpr (by omega)
  unfold decode_utf8
  simp only [hge, hlt, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds (out.push b0) (Hiss.len out) hlo (by simp [hlen_out])]
  have hidx : (Hiss.len out).toInt.toNat = out.size := by omega
  simp only [hidx, Array.getElem_push_eq, h, ↓reduceIte, bind, Except.bind, pure, Except.pure]

private theorem decode_utf8_2_prefix (out : Array UInt8) (b0 b1 : UInt8)
    (h0 : b0 >= 0xC2 && b0 <= 0xDF) (h1 : is_cont_byte b1 = true)
    (hsz : out.size + 2 < 2 ^ 63) :
    decode_utf8 ((out.push b0).push b1) (Hiss.len out) =
      .ok ((Hiss.shl (Hiss.cast (b0 &&& 0x1F) : UInt32) 6) ||| (Hiss.cast (b1 &&& 0x3F) : UInt32),
        true, Hiss.len out + 2) := by
  let arr := (out.push b0).push b1
  have hsz_arr : arr.size = out.size + 2 := by simp [arr]
  have hlo : 0 ≤ (Hiss.len out).toInt := by
    rw [Hiss.len, int64_toInt_ofNat_lt (by omega)]; omega
  have hlen_out : (Hiss.len out).toInt = (out.size : Int) :=
    int64_toInt_ofNat_lt (by omega)
  have hlen_arr : (Hiss.len arr).toInt = (out.size : Int) + 2 := by
    rw [Hiss.len, hsz_arr, int64_toInt_ofNat_lt (by omega)]; omega
  have ha1 : (Hiss.len out + 1).toInt = (out.size : Int) + 1 := by
    simpa [hlen_out] using int64_add_ofNat_toInt (Hiss.len out) 1 hlo (by omega)
  have hge : Hiss.len out >= 0 := by
    change (0 : Int64) ≤ Hiss.len out
    exact Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
  have hlt0 : Hiss.len out < Hiss.len arr := Int64.lt_iff_toInt_lt.mpr (by omega)
  have hlt1 : Hiss.len out + 1 < Hiss.len arr := Int64.lt_iff_toInt_lt.mpr (by omega)
  have hn1 : ¬ (b0 < 0x80) := by bv_decide
  have hget0 : arr[(Hiss.len out).toInt.toNat]'(by omega) = b0 := by
    have hi : (Hiss.len out).toInt.toNat = out.size := by omega
    simp only [arr, hi]
    rw [get_push_before _ _ _ (by simp), get_push_at _ _ _ rfl]
  have hget1 : arr[(Hiss.len out + 1).toInt.toNat]'(by omega) = b1 := by
    have hi : (Hiss.len out + 1).toInt.toNat = out.size + 1 := by omega
    simp only [arr, hi]
    rw [get_push_at _ _ _ (by simp)]
  change decode_utf8 arr (Hiss.len out) = _
  unfold decode_utf8
  simp only [hge, hlt0, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds arr (Hiss.len out) hlo (by omega), hget0]
  simp only [bind, Except.bind, pure, Except.pure, hn1, h0, ↓reduceIte, hlt1]
  rw [Hiss.get_of_bounds arr (Hiss.len out + 1) (by omega) (by omega), hget1]
  simp only [bind, Except.bind, pure, Except.pure, h1, ↓reduceIte]

private theorem decode_utf8_3_prefix (out : Array UInt8) (b0 b1 b2 : UInt8)
    (h0 : b0 >= 0xE0 && b0 <= 0xEF)
    (h1lo : ¬ (b1 < (if b0 == 0xE0 then 0xA0 else 0x80)))
    (h1hi : ¬ (b1 > (if b0 == 0xED then 0x9F else 0xBF)))
    (h2 : is_cont_byte b2 = true)
    (hsz : out.size + 3 < 2 ^ 63) :
    decode_utf8 (((out.push b0).push b1).push b2) (Hiss.len out) =
      .ok (((Hiss.shl (Hiss.cast (b0 &&& 0x0F) : UInt32) 12) |||
            (Hiss.shl (Hiss.cast (b1 &&& 0x3F) : UInt32) 6)) |||
            (Hiss.cast (b2 &&& 0x3F) : UInt32), true, Hiss.len out + 3) := by
  let arr := ((out.push b0).push b1).push b2
  have hsz_arr : arr.size = out.size + 3 := by simp [arr]
  have hlo : 0 ≤ (Hiss.len out).toInt := by
    rw [Hiss.len, int64_toInt_ofNat_lt (by omega)]; omega
  have hlen_out : (Hiss.len out).toInt = (out.size : Int) :=
    int64_toInt_ofNat_lt (by omega)
  have hlen_arr : (Hiss.len arr).toInt = (out.size : Int) + 3 := by
    rw [Hiss.len, hsz_arr, int64_toInt_ofNat_lt (by omega)]; omega
  have ha1 : (Hiss.len out + 1).toInt = (out.size : Int) + 1 := by
    simpa [hlen_out] using int64_add_ofNat_toInt (Hiss.len out) 1 hlo (by omega)
  have ha2 : (Hiss.len out + 2).toInt = (out.size : Int) + 2 := by
    simpa [hlen_out] using int64_add_ofNat_toInt (Hiss.len out) 2 hlo (by omega)
  have hge : Hiss.len out >= 0 := by
    change (0 : Int64) ≤ Hiss.len out
    exact Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
  have hlt0 : Hiss.len out < Hiss.len arr := Int64.lt_iff_toInt_lt.mpr (by omega)
  have hnge1 : ¬ (Hiss.len out + 1 >= Hiss.len arr) := by
    intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
  have hnge2 : ¬ (Hiss.len out + 2 >= Hiss.len arr) := by
    intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
  have hn1 : ¬ (b0 < 0x80) := by bv_decide
  have hnot2 : (b0 >= 0xC2 && b0 <= 0xDF) = false := by bv_decide
  have hget0 : arr[(Hiss.len out).toInt.toNat]'(by omega) = b0 := by
    have hi : (Hiss.len out).toInt.toNat = out.size := by omega
    simp only [arr, hi]
    rw [get_push_before _ _ _ (by simp only [Array.size_push]; omega),
        get_push_before _ _ _ (by simp only [Array.size_push]; omega),
        get_push_at _ _ _ rfl]
  have hget1 : arr[(Hiss.len out + 1).toInt.toNat]'(by omega) = b1 := by
    have hi : (Hiss.len out + 1).toInt.toNat = out.size + 1 := by omega
    simp only [arr, hi]
    rw [get_push_before _ _ _ (by simp only [Array.size_push]; omega),
        get_push_at _ _ _ (by simp only [Array.size_push])]
  have hget2 : arr[(Hiss.len out + 2).toInt.toNat]'(by omega) = b2 := by
    have hi : (Hiss.len out + 2).toInt.toNat = out.size + 2 := by omega
    simp only [arr, hi]
    rw [get_push_at _ _ _ (by simp only [Array.size_push])]
  change decode_utf8 arr (Hiss.len out) = _
  unfold decode_utf8
  simp only [hge, hlt0, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds arr (Hiss.len out) hlo (by omega), hget0]
  simp only [bind, Except.bind, pure, Except.pure, hn1, hnot2, h0, ↓reduceIte, hnge1, hnge2]
  rw [Hiss.get_of_bounds arr (Hiss.len out + 1) (by omega) (by omega), hget1]
  rw [Hiss.get_of_bounds arr (Hiss.len out + 2) (by omega) (by omega), hget2]
  simp only [bind, Except.bind, pure, Except.pure, decide_eq_false h1lo, decide_eq_false h1hi,
    h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem decode_utf8_4_prefix (out : Array UInt8) (b0 b1 b2 b3 : UInt8)
    (h0 : b0 >= 0xF0 && b0 <= 0xF4)
    (h1lo : ¬ (b1 < (if b0 == 0xF0 then 0x90 else 0x80)))
    (h1hi : ¬ (b1 > (if b0 == 0xF4 then 0x8F else 0xBF)))
    (h2 : is_cont_byte b2 = true)
    (h3 : is_cont_byte b3 = true)
    (hsz : out.size + 4 < 2 ^ 63) :
    decode_utf8 ((((out.push b0).push b1).push b2).push b3) (Hiss.len out) =
      .ok ((((Hiss.shl (Hiss.cast (b0 &&& 0x07) : UInt32) 18) |||
            (Hiss.shl (Hiss.cast (b1 &&& 0x3F) : UInt32) 12)) |||
            (Hiss.shl (Hiss.cast (b2 &&& 0x3F) : UInt32) 6)) |||
            (Hiss.cast (b3 &&& 0x3F) : UInt32), true, Hiss.len out + 4) := by
  let arr := (((out.push b0).push b1).push b2).push b3
  have hsz_arr : arr.size = out.size + 4 := by simp [arr]
  have hlo : 0 ≤ (Hiss.len out).toInt := by
    rw [Hiss.len, int64_toInt_ofNat_lt (by omega)]; omega
  have hlen_out : (Hiss.len out).toInt = (out.size : Int) :=
    int64_toInt_ofNat_lt (by omega)
  have hlen_arr : (Hiss.len arr).toInt = (out.size : Int) + 4 := by
    rw [Hiss.len, hsz_arr, int64_toInt_ofNat_lt (by omega)]; omega
  have ha1 : (Hiss.len out + 1).toInt = (out.size : Int) + 1 := by
    simpa [hlen_out] using int64_add_ofNat_toInt (Hiss.len out) 1 hlo (by omega)
  have ha2 : (Hiss.len out + 2).toInt = (out.size : Int) + 2 := by
    simpa [hlen_out] using int64_add_ofNat_toInt (Hiss.len out) 2 hlo (by omega)
  have ha3 : (Hiss.len out + 3).toInt = (out.size : Int) + 3 := by
    simpa [hlen_out] using int64_add_ofNat_toInt (Hiss.len out) 3 hlo (by omega)
  have hge : Hiss.len out >= 0 := by
    change (0 : Int64) ≤ Hiss.len out
    exact Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
  have hlt0 : Hiss.len out < Hiss.len arr := Int64.lt_iff_toInt_lt.mpr (by omega)
  have hnge1 : ¬ (Hiss.len out + 1 >= Hiss.len arr) := by
    intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
  have hnge2 : ¬ (Hiss.len out + 2 >= Hiss.len arr) := by
    intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
  have hnge3 : ¬ (Hiss.len out + 3 >= Hiss.len arr) := by
    intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
  have hn1 : ¬ (b0 < 0x80) := by bv_decide
  have hnot2 : (b0 >= 0xC2 && b0 <= 0xDF) = false := by bv_decide
  have hnot3 : (b0 >= 0xE0 && b0 <= 0xEF) = false := by bv_decide
  have hget0 : arr[(Hiss.len out).toInt.toNat]'(by omega) = b0 := by
    have hi : (Hiss.len out).toInt.toNat = out.size := by omega
    simp only [arr, hi]
    rw [get_push_before _ _ _ (by simp only [Array.size_push]; omega),
        get_push_before _ _ _ (by simp only [Array.size_push]; omega),
        get_push_before _ _ _ (by simp only [Array.size_push]; omega),
        get_push_at _ _ _ rfl]
  have hget1 : arr[(Hiss.len out + 1).toInt.toNat]'(by omega) = b1 := by
    have hi : (Hiss.len out + 1).toInt.toNat = out.size + 1 := by omega
    simp only [arr, hi]
    rw [get_push_before _ _ _ (by simp only [Array.size_push]; omega),
        get_push_before _ _ _ (by simp only [Array.size_push]; omega),
        get_push_at _ _ _ (by simp only [Array.size_push])]
  have hget2 : arr[(Hiss.len out + 2).toInt.toNat]'(by omega) = b2 := by
    have hi : (Hiss.len out + 2).toInt.toNat = out.size + 2 := by omega
    simp only [arr, hi]
    rw [get_push_before _ _ _ (by simp only [Array.size_push]; omega),
        get_push_at _ _ _ (by simp only [Array.size_push])]
  have hget3 : arr[(Hiss.len out + 3).toInt.toNat]'(by omega) = b3 := by
    have hi : (Hiss.len out + 3).toInt.toNat = out.size + 3 := by omega
    simp only [arr, hi]
    rw [get_push_at _ _ _ (by simp only [Array.size_push])]
  change decode_utf8 arr (Hiss.len out) = _
  unfold decode_utf8
  simp only [hge, hlt0, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds arr (Hiss.len out) hlo (by omega), hget0]
  simp only [bind, Except.bind, pure, Except.pure, hn1, hnot2, hnot3, h0, ↓reduceIte, hnge1, hnge2, hnge3]
  rw [Hiss.get_of_bounds arr (Hiss.len out + 1) (by omega) (by omega), hget1]
  rw [Hiss.get_of_bounds arr (Hiss.len out + 2) (by omega) (by omega), hget2]
  rw [Hiss.get_of_bounds arr (Hiss.len out + 3) (by omega) (by omega), hget3]
  simp only [bind, Except.bind, pure, Except.pure, decide_eq_false h1lo, decide_eq_false h1hi,
    h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Every valid Unicode scalar value appended to any prefix `out` round-trips cleanly
at `pos = Hiss.len out`. -/
theorem append_decode_roundtrip_prefix (out : Array UInt8) (cp : UInt32)
    (hmax : cp ≤ 0x10FFFF) (hsurr : cp < 0xD800 ∨ cp > 0xDFFF)
    (hsz : out.size + 4 < 2 ^ 63) :
    decode_utf8 (append_utf8 out cp) (Hiss.len out) =
      .ok (cp, true, Hiss.len (append_utf8 out cp)) := by
  have h1 : cp < 0x80 ∨ (0x80 ≤ cp ∧ cp < 0x800) ∨ (0x800 ≤ cp ∧ cp < 0x10000) ∨
      (0x10000 ≤ cp ∧ cp ≤ 0x10FFFF) := by
    bv_decide
  have hnot_bad : (decide (cp > 0x10FFFF) || (decide (cp ≥ 0xD800) && decide (cp ≤ 0xDFFF))) = false := by
    bv_decide
  have hc6 : UInt32.ofNat (6 % 32) = 6 := by decide
  have hc12 : UInt32.ofNat (12 % 32) = 12 := by decide
  have hc18 : UInt32.ofNat (18 % 32) = 18 := by decide
  have hlo : 0 ≤ (Hiss.len out).toInt := by
    rw [Hiss.len, int64_toInt_ofNat_lt (by omega)]; omega
  have hlen_out : (Hiss.len out).toInt = (out.size : Int) :=
    int64_toInt_ofNat_lt (by omega)
  have hlen_add : ∀ k : Nat, k ≤ 4 → Hiss.len out + Int64.ofNat k = Int64.ofNat (out.size + k) := by
    intro k hk
    apply Int64.toBitVec_inj.mp
    apply BitVec.eq_of_toInt_eq
    change (Hiss.len out + Int64.ofNat k).toInt = (Int64.ofNat (out.size + k)).toInt
    rw [int64_add_ofNat_toInt (Hiss.len out) k hlo (by omega), hlen_out,
        int64_toInt_ofNat_lt (by omega)]
    omega
  rcases h1 with h | ⟨hlo_cp, hhi_cp⟩ | ⟨hlo_cp, hhi_cp⟩ | ⟨hlo_cp, hhi_cp⟩
  · have happ : append_utf8 out cp = out.push (Hiss.cast cp : UInt8) := by
      simp [append_utf8, hnot_bad, h]
    rw [happ, decode_utf8_1_prefix out _ (by simp only [cast_u32_u8_eq, UInt8.lt_iff_toBitVec_lt]; bv_decide) (by omega)]
    have hpos : Hiss.len out + 1 = Hiss.len (out.push (Hiss.cast cp : UInt8)) := by
      simpa [Hiss.len, Array.size_push] using hlen_add 1 (by omega)
    rw [hpos]
    simp only [cast_u8_u32_eq, cast_u32_u8_eq]
    have hval : (UInt32.ofBitVec ((UInt8.ofBitVec (cp.toBitVec.setWidth 8)).toBitVec.setWidth 32)) = cp := by
      apply UInt32.eq_of_toBitVec_eq; bv_decide
    rw [hval]
  · have hge80 : ¬ (cp < 0x80) := by bv_decide
    let b0 : UInt8 := Hiss.cast (0xC0 ||| Hiss.shr cp 6)
    let b1 : UInt8 := Hiss.cast (0x80 ||| (cp &&& 0x3F))
    have happ : append_utf8 out cp = (out.push b0).push b1 := by
      simp [append_utf8, hnot_bad, hge80, hhi_cp, b0, b1]
    rw [happ, decode_utf8_2_prefix out b0 b1]
    · have hpos : Hiss.len out + 2 = Hiss.len ((out.push b0).push b1) := by
        simpa [Hiss.len, Array.size_push, Nat.add_assoc] using hlen_add 2 (by omega)
      rw [hpos]
      congr 1; congr 1
      apply UInt32.eq_of_toBitVec_eq
      simp only [b0, b1, cast_u32_u8_eq, cast_u8_u32_eq, shl_u32_nat_eq, shr_u32_nat_eq, hc6]
      bv_decide
    · simp only [b0, cast_u32_u8_eq, shr_u32_nat_eq, hc6]; bv_decide
    · simp only [b1, is_cont_byte, Id.run, pure, Pure.pure, cast_u32_u8_eq]; bv_decide
    · omega
  · have hge80 : ¬ (cp < 0x80) := by bv_decide
    have hge800 : ¬ (cp < 0x800) := by bv_decide
    let b0 : UInt8 := Hiss.cast (0xE0 ||| Hiss.shr cp 12)
    let b1 : UInt8 := Hiss.cast (0x80 ||| ((Hiss.shr cp 6) &&& 0x3F))
    let b2 : UInt8 := Hiss.cast (0x80 ||| (cp &&& 0x3F))
    have happ : append_utf8 out cp = ((out.push b0).push b1).push b2 := by
      simp [append_utf8, hnot_bad, hge80, hge800, hhi_cp, b0, b1, b2]
    rw [happ, decode_utf8_3_prefix out b0 b1 b2]
    · have hpos : Hiss.len out + 3 = Hiss.len (((out.push b0).push b1).push b2) := by
        simpa [Hiss.len, Array.size_push, Nat.add_assoc] using hlen_add 3 (by omega)
      rw [hpos]
      congr 1; congr 1
      apply UInt32.eq_of_toBitVec_eq
      simp only [b0, b1, b2, cast_u32_u8_eq, cast_u8_u32_eq, shl_u32_nat_eq, shr_u32_nat_eq, hc6, hc12]
      bv_decide
    · simp only [b0, cast_u32_u8_eq, shr_u32_nat_eq, hc12]; bv_decide
    · simp only [b0, b1, cast_u32_u8_eq, shr_u32_nat_eq, hc6, hc12]; split <;> bv_decide
    · simp only [b0, b1, cast_u32_u8_eq, shr_u32_nat_eq, hc6, hc12]; split <;> bv_decide
    · simp only [b2, is_cont_byte, Id.run, pure, Pure.pure, cast_u32_u8_eq]; bv_decide
    · omega
  · have hge80 : ¬ (cp < 0x80) := by bv_decide
    have hge800 : ¬ (cp < 0x800) := by bv_decide
    have hge10000 : ¬ (cp < 0x10000) := by bv_decide
    let b0 : UInt8 := Hiss.cast (0xF0 ||| Hiss.shr cp 18)
    let b1 : UInt8 := Hiss.cast (0x80 ||| ((Hiss.shr cp 12) &&& 0x3F))
    let b2 : UInt8 := Hiss.cast (0x80 ||| ((Hiss.shr cp 6) &&& 0x3F))
    let b3 : UInt8 := Hiss.cast (0x80 ||| (cp &&& 0x3F))
    have happ : append_utf8 out cp = (((out.push b0).push b1).push b2).push b3 := by
      simp [append_utf8, hnot_bad, hge80, hge800, hge10000, b0, b1, b2, b3]
    rw [happ, decode_utf8_4_prefix out b0 b1 b2 b3]
    · have hpos : Hiss.len out + 4 = Hiss.len ((((out.push b0).push b1).push b2).push b3) := by
        simpa [Hiss.len, Array.size_push, Nat.add_assoc] using hlen_add 4 (by omega)
      rw [hpos]
      congr 1; congr 1
      apply UInt32.eq_of_toBitVec_eq
      simp only [b0, b1, b2, b3, cast_u32_u8_eq, cast_u8_u32_eq, shl_u32_nat_eq, shr_u32_nat_eq, hc6, hc12, hc18]
      bv_decide
    · simp only [b0, cast_u32_u8_eq, shr_u32_nat_eq, hc18]; bv_decide
    · simp only [b0, b1, cast_u32_u8_eq, shr_u32_nat_eq, hc12, hc18]; split <;> bv_decide
    · simp only [b0, b1, cast_u32_u8_eq, shr_u32_nat_eq, hc12, hc18]; split <;> bv_decide
    · simp only [b2, is_cont_byte, Id.run, pure, Pure.pure, cast_u32_u8_eq, shr_u32_nat_eq, hc6]; bv_decide
    · simp only [b3, is_cont_byte, Id.run, pure, Pure.pure, cast_u32_u8_eq]; bv_decide
    · omega

/-- `decode_utf8` is immune to `Int64` wraparound for all `data.size < 2 ^ 63`:
each step checks `pos + k < data.size` sequentially before computing `pos + (k + 1)`,
so `pos + 1`, `pos + 2`, `pos + 3`, and `pos + 4` stay strictly below `2 ^ 63`.
(Unlike `HissIcuProofs.Gen.Utf8.decode_raw_seq` or `HissAnserProofs.Gen.Wal.decode_u32_le`.) -/
theorem decode_utf8_advances_no_wrap (data : Array UInt8) (pos : Int64)
    (hlo : 0 ≤ pos.toInt) (hhi : pos.toInt.toNat < data.size) (hsz : data.size < 2 ^ 63) :
    ∃ cp ok pos',
      decode_utf8 data pos = .ok (cp, ok, pos') ∧
      pos.toInt < pos'.toInt ∧
      pos'.toInt ≤ data.size := by
  have hlen : (Hiss.len data).toInt = (data.size : Int) := int64_toInt_ofNat_lt hsz
  have hpos_ge : pos >= 0 := by
    change (0 : Int64) ≤ pos
    exact Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
  have hpos_lt : pos < Hiss.len data := Int64.lt_iff_toInt_lt.mpr (by omega)
  have h1 : (pos + 1).toInt = pos.toInt + 1 := by
    simpa using int64_add_ofNat_toInt pos 1 hlo (by omega)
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
    · have h2 : (pos + 2).toInt = pos.toInt + 2 := by
        simpa using int64_add_ofNat_toInt pos 2 hlo (by omega)
      have h1lt : pos + 1 < Hiss.len data := Int64.lt_iff_toInt_lt.mpr (by omega)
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
    · have h2 : (pos + 2).toInt = pos.toInt + 2 := by
        simpa using int64_add_ofNat_toInt pos 2 hlo (by omega)
      have h1lt : ¬ (pos + 1 >= Hiss.len data) := by intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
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
          · have h3 : (pos + 3).toInt = pos.toInt + 3 := by
              simpa using int64_add_ofNat_toInt pos 3 hlo (by omega)
            have h2lt : ¬ (pos + 2 >= Hiss.len data) := by intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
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
    · have h2 : (pos + 2).toInt = pos.toInt + 2 := by
        simpa using int64_add_ofNat_toInt pos 2 hlo (by omega)
      have h1lt : ¬ (pos + 1 >= Hiss.len data) := by intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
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
          · have h3 : (pos + 3).toInt = pos.toInt + 3 := by
              simpa using int64_add_ofNat_toInt pos 3 hlo (by omega)
            have h2lt : ¬ (pos + 2 >= Hiss.len data) := by intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
            simp only [h2lt, ↓reduceIte]
            rw [Hiss.get_of_bounds data (pos + 2) (by omega) (by omega)]
            dsimp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
            cases hk2 : is_cont_byte data[(pos + 2).toInt.toNat]
            · refine ⟨UTF8_REPLACEMENT, false, pos + 2, by simp only [Bool.not_false, ↓reduceIte], by omega, by omega⟩
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hb3 : pos.toInt + 3 < data.size
              · have h4 : (pos + 4).toInt = pos.toInt + 4 := by
                  simpa using int64_add_ofNat_toInt pos 4 hlo (by omega)
                have h3lt : ¬ (pos + 3 >= Hiss.len data) := by intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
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

-- Invalid, overlong, and surrogate rejection theorems for `decode_utf8`.
private theorem decode_utf8_rejects_bad_lead (data : Array UInt8) (pos : Int64)
    (hlo : 0 ≤ pos.toInt) (hhi : pos.toInt.toNat < data.size) (hsz : data.size < 2 ^ 63)
    (hbad : let b0 := data[pos.toInt.toNat]
            ¬ (b0 < 0x80) ∧
            (b0 >= 0xC2 && b0 <= 0xDF) = false ∧
            (b0 >= 0xE0 && b0 <= 0xEF) = false ∧
            (b0 >= 0xF0 && b0 <= 0xF4) = false) :
    decode_utf8 data pos = .ok (UTF8_REPLACEMENT, false, pos + 1) := by
  have hlen : (Hiss.len data).toInt = (data.size : Int) := int64_toInt_ofNat_lt hsz
  have hpos_ge : pos >= 0 := by
    change (0 : Int64) ≤ pos
    exact Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
  have hpos_lt : pos < Hiss.len data := Int64.lt_iff_toInt_lt.mpr (by omega)
  rcases hbad with ⟨h1, h2, h3, h4⟩
  unfold decode_utf8
  simp only [hpos_ge, hpos_lt, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds data pos hlo hhi]
  simp only [bind, Except.bind, pure, Except.pure, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]

theorem decode_utf8_rejects_cont_lead (data : Array UInt8) (pos : Int64)
    (hlo : 0 ≤ pos.toInt) (hhi : pos.toInt.toNat < data.size) (hsz : data.size < 2 ^ 63)
    (hb : is_cont_byte data[pos.toInt.toNat] = true) :
    decode_utf8 data pos = .ok (UTF8_REPLACEMENT, false, pos + 1) := by
  apply decode_utf8_rejects_bad_lead data pos hlo hhi hsz
  rw [is_cont_byte_iff] at hb
  rcases hb with ⟨h1, h2⟩
  refine ⟨by bv_decide, by bv_decide, by bv_decide, by bv_decide⟩

theorem decode_utf8_rejects_overlong_2_lead (data : Array UInt8) (pos : Int64)
    (hlo : 0 ≤ pos.toInt) (hhi : pos.toInt.toNat < data.size) (hsz : data.size < 2 ^ 63)
    (hb : data[pos.toInt.toNat] = 0xC0 ∨ data[pos.toInt.toNat] = 0xC1) :
    decode_utf8 data pos = .ok (UTF8_REPLACEMENT, false, pos + 1) := by
  apply decode_utf8_rejects_bad_lead data pos hlo hhi hsz
  rcases hb with h | h <;> (dsimp only; rw [h]; decide)

theorem decode_utf8_rejects_high_lead (data : Array UInt8) (pos : Int64)
    (hlo : 0 ≤ pos.toInt) (hhi : pos.toInt.toNat < data.size) (hsz : data.size < 2 ^ 63)
    (hb : 0xF5 ≤ data[pos.toInt.toNat]) :
    decode_utf8 data pos = .ok (UTF8_REPLACEMENT, false, pos + 1) := by
  apply decode_utf8_rejects_bad_lead data pos hlo hhi hsz
  refine ⟨by bv_decide, by bv_decide, by bv_decide, by bv_decide⟩

theorem decode_utf8_rejects_bad_cont_2 (data : Array UInt8) (pos : Int64)
    (hlo : 0 ≤ pos.toInt) (hhi : pos.toInt.toNat + 1 < data.size) (hsz : data.size < 2 ^ 63)
    (hb0 : 0xC2 ≤ data[pos.toInt.toNat]'(by omega) ∧ data[pos.toInt.toNat]'(by omega) ≤ 0xDF)
    (hb1 : is_cont_byte (data[pos.toInt.toNat + 1]'(by omega)) = false) :
    decode_utf8 data pos = .ok (UTF8_REPLACEMENT, false, pos + 1) := by
  have hlen : (Hiss.len data).toInt = (data.size : Int) := int64_toInt_ofNat_lt hsz
  have ha1 : (pos + 1).toInt = pos.toInt + 1 := by
    simpa using int64_add_ofNat_toInt pos 1 hlo (by omega)
  have hpos_ge : pos >= 0 := by
    change (0 : Int64) ≤ pos
    exact Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
  have hpos_lt : pos < Hiss.len data := Int64.lt_iff_toInt_lt.mpr (by omega)
  have h1lt : pos + 1 < Hiss.len data := Int64.lt_iff_toInt_lt.mpr (by omega)
  have hidx1 : (pos + 1).toInt.toNat = pos.toInt.toNat + 1 := by omega
  rcases hb0 with ⟨h0l, h0h⟩
  have hnot1 : ¬ (data[pos.toInt.toNat]'(by omega) < 0x80) := by
    generalize data[pos.toInt.toNat]'(by omega) = b0 at h0l h0h ⊢
    bv_decide
  have hyes2 : (data[pos.toInt.toNat]'(by omega) >= 0xC2 && data[pos.toInt.toNat]'(by omega) <= 0xDF) = true := by
    generalize data[pos.toInt.toNat]'(by omega) = b0 at h0l h0h ⊢
    bv_decide
  unfold decode_utf8
  simp only [hpos_ge, hpos_lt, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds data pos hlo (by omega)]
  simp only [bind, Except.bind, pure, Except.pure, hnot1, hyes2, ↓reduceIte, h1lt]
  rw [Hiss.get_of_bounds data (pos + 1) (by omega) (by omega)]
  simp only [hidx1, hb1, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte]

theorem decode_utf8_rejects_overlong_3 (data : Array UInt8) (pos : Int64)
    (hlo : 0 ≤ pos.toInt) (hhi : pos.toInt.toNat + 1 < data.size) (hsz : data.size < 2 ^ 63)
    (hb0 : data[pos.toInt.toNat]'(by omega) = 0xE0)
    (hb1 : data[pos.toInt.toNat + 1]'(by omega) < 0xA0) :
    decode_utf8 data pos = .ok (UTF8_REPLACEMENT, false, pos + 1) := by
  have hlen : (Hiss.len data).toInt = (data.size : Int) := int64_toInt_ofNat_lt hsz
  have ha1 : (pos + 1).toInt = pos.toInt + 1 := by
    simpa using int64_add_ofNat_toInt pos 1 hlo (by omega)
  have hpos_ge : pos >= 0 := by
    change (0 : Int64) ≤ pos
    exact Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
  have hpos_lt : pos < Hiss.len data := Int64.lt_iff_toInt_lt.mpr (by omega)
  have hnge1 : ¬ (pos + 1 >= Hiss.len data) := by intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
  have hidx1 : (pos + 1).toInt.toNat = pos.toInt.toNat + 1 := by omega
  unfold decode_utf8
  simp only [hpos_ge, hpos_lt, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds data pos hlo (by omega)]
  simp only [hb0, bind, Except.bind, pure, Except.pure, hnge1, ↓reduceIte]
  rw [Hiss.get_of_bounds data (pos + 1) (by omega) (by omega)]
  simp only [hidx1, hb1, decide_true, bind, Except.bind, pure, Except.pure, ↓reduceIte]
  simp only [show ¬ ((0xE0 : UInt8) < 0x80) by decide,
        show ((0xE0 : UInt8) >= 0xC2 && (0xE0 : UInt8) <= 0xDF) = false by decide,
        show ((0xE0 : UInt8) >= 0xE0 && (0xE0 : UInt8) <= 0xEF) = true by decide,
        show ((0xE0 : UInt8) == 0xE0) = true by decide,
        show ((0xE0 : UInt8) == 0xED) = false by decide,
        Bool.false_eq_true, ↓reduceIte, hnge1, hb1, decide_true,
        bind, Except.bind, pure, Except.pure]

theorem decode_utf8_rejects_surrogate (data : Array UInt8) (pos : Int64)
    (hlo : 0 ≤ pos.toInt) (hhi : pos.toInt.toNat + 1 < data.size) (hsz : data.size < 2 ^ 63)
    (hb0 : data[pos.toInt.toNat]'(by omega) = 0xED)
    (hb1 : 0xA0 ≤ data[pos.toInt.toNat + 1]'(by omega)) :
    decode_utf8 data pos = .ok (UTF8_REPLACEMENT, false, pos + 1) := by
  have hlen : (Hiss.len data).toInt = (data.size : Int) := int64_toInt_ofNat_lt hsz
  have ha1 : (pos + 1).toInt = pos.toInt + 1 := by
    simpa using int64_add_ofNat_toInt pos 1 hlo (by omega)
  have hpos_ge : pos >= 0 := by
    change (0 : Int64) ≤ pos
    exact Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
  have hpos_lt : pos < Hiss.len data := Int64.lt_iff_toInt_lt.mpr (by omega)
  have hnge1 : ¬ (pos + 1 >= Hiss.len data) := by intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
  have hidx1 : (pos + 1).toInt.toNat = pos.toInt.toNat + 1 := by omega
  have hgt9f : data[pos.toInt.toNat + 1]'(by omega) > 0x9F := by bv_decide
  have hge80 : ¬ (data[pos.toInt.toNat + 1]'(by omega) < 0x80) := by bv_decide
  unfold decode_utf8
  simp only [hpos_ge, hpos_lt, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds data pos hlo (by omega)]
  rw [Hiss.get_of_bounds data (pos + 1) (by omega) (by omega)]
  simp only [hb0, hidx1, hge80, hgt9f, hnge1,
        show ¬ ((0xED : UInt8) < 0x80) by decide,
        show ((0xED : UInt8) >= 0xC2 && (0xED : UInt8) <= 0xDF) = false by decide,
        show ((0xED : UInt8) >= 0xE0 && (0xED : UInt8) <= 0xEF) = true by decide,
        show ((0xED : UInt8) == 0xE0) = false by decide,
        show ((0xED : UInt8) == 0xED) = true by decide,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure]

theorem decode_utf8_rejects_overlong_4 (data : Array UInt8) (pos : Int64)
    (hlo : 0 ≤ pos.toInt) (hhi : pos.toInt.toNat + 1 < data.size) (hsz : data.size < 2 ^ 63)
    (hb0 : data[pos.toInt.toNat]'(by omega) = 0xF0)
    (hb1 : data[pos.toInt.toNat + 1]'(by omega) < 0x90) :
    decode_utf8 data pos = .ok (UTF8_REPLACEMENT, false, pos + 1) := by
  have hlen : (Hiss.len data).toInt = (data.size : Int) := int64_toInt_ofNat_lt hsz
  have ha1 : (pos + 1).toInt = pos.toInt + 1 := by
    simpa using int64_add_ofNat_toInt pos 1 hlo (by omega)
  have hpos_ge : pos >= 0 := by
    change (0 : Int64) ≤ pos
    exact Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
  have hpos_lt : pos < Hiss.len data := Int64.lt_iff_toInt_lt.mpr (by omega)
  have hnge1 : ¬ (pos + 1 >= Hiss.len data) := by intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
  have hidx1 : (pos + 1).toInt.toNat = pos.toInt.toNat + 1 := by omega
  unfold decode_utf8
  simp only [hpos_ge, hpos_lt, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds data pos hlo (by omega)]
  rw [Hiss.get_of_bounds data (pos + 1) (by omega) (by omega)]
  simp only [hb0, hidx1, hb1, hnge1,
        show ¬ ((0xF0 : UInt8) < 0x80) by decide,
        show ((0xF0 : UInt8) >= 0xC2 && (0xF0 : UInt8) <= 0xDF) = false by decide,
        show ((0xF0 : UInt8) >= 0xE0 && (0xF0 : UInt8) <= 0xEF) = false by decide,
        show ((0xF0 : UInt8) >= 0xF0 && (0xF0 : UInt8) <= 0xF4) = true by decide,
        show ((0xF0 : UInt8) == 0xF0) = true by decide,
        show ((0xF0 : UInt8) == 0xF4) = false by decide,
        decide_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure]

theorem decode_utf8_rejects_above_max (data : Array UInt8) (pos : Int64)
    (hlo : 0 ≤ pos.toInt) (hhi : pos.toInt.toNat + 1 < data.size) (hsz : data.size < 2 ^ 63)
    (hb0 : data[pos.toInt.toNat]'(by omega) = 0xF4)
    (hb1 : 0x8F < data[pos.toInt.toNat + 1]'(by omega)) :
    decode_utf8 data pos = .ok (UTF8_REPLACEMENT, false, pos + 1) := by
  have hlen : (Hiss.len data).toInt = (data.size : Int) := int64_toInt_ofNat_lt hsz
  have ha1 : (pos + 1).toInt = pos.toInt + 1 := by
    simpa using int64_add_ofNat_toInt pos 1 hlo (by omega)
  have hpos_ge : pos >= 0 := by
    change (0 : Int64) ≤ pos
    exact Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
  have hpos_lt : pos < Hiss.len data := Int64.lt_iff_toInt_lt.mpr (by omega)
  have hnge1 : ¬ (pos + 1 >= Hiss.len data) := by intro hh; have := Int64.le_iff_toInt_le.mp hh; omega
  have hidx1 : (pos + 1).toInt.toNat = pos.toInt.toNat + 1 := by omega
  have hge80 : ¬ (data[pos.toInt.toNat + 1]'(by omega) < 0x80) := by bv_decide
  unfold decode_utf8
  simp only [hpos_ge, hpos_lt, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds data pos hlo (by omega)]
  rw [Hiss.get_of_bounds data (pos + 1) (by omega) (by omega)]
  simp only [hb0, hidx1, hge80, hb1, hnge1,
        show ¬ ((0xF4 : UInt8) < 0x80) by decide,
        show ((0xF4 : UInt8) >= 0xC2 && (0xF4 : UInt8) <= 0xDF) = false by decide,
        show ((0xF4 : UInt8) >= 0xE0 && (0xF4 : UInt8) <= 0xEF) = false by decide,
        show ((0xF4 : UInt8) >= 0xF0 && (0xF4 : UInt8) <= 0xF4) = true by decide,
        show ((0xF4 : UInt8) == 0xF0) = false by decide,
        show ((0xF4 : UInt8) == 0xF4) = true by decide,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure]

-- `ascii_eq_ignore_case` loop characterization, reflexivity, symmetry, and positive proof.
private theorem ascii_eq_list_spec (a b : Array UInt8) (xs : List Nat)
    (hres : ∀ k ∈ xs, k < a.size ∧ k < b.size) (hsz : xs.all (fun k => decide (k < 2 ^ 63)) = true) :
    ForIn.forIn xs ((none : Option Bool), ())
      (fun (k : Nat) (_ : Option Bool × Unit) => (do
        let x ← Hiss.get a (0 + Int64.ofNat k)
        let y ← Hiss.get b (0 + Int64.ofNat k)
        if ascii_lower_byte x != ascii_lower_byte y then
          pure (ForInStep.done (some false, ()))
        else
          pure (ForInStep.yield (none, ())) : Res (ForInStep (Option Bool × Unit)))) =
    Except.ok (
      if xs.any (fun k => ascii_lower_byte a[k]! != ascii_lower_byte b[k]!) then some false else none,
      ()) := by
  induction xs with
  | nil => simp [pure, Except.pure]
  | cons k rest ih =>
    have ⟨hka, hkb⟩ := hres k (by simp)
    have hlt63 : k < 2 ^ 63 := by
      rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hsz; exact hsz.1
    have hrest63 : rest.all (fun j => decide (j < 2 ^ 63)) = true := by
      rw [List.all_cons, Bool.and_eq_true] at hsz; exact hsz.2
    have hk_to : (0 + Int64.ofNat k).toInt = (k : Int) := by
      simpa using int64_toInt_ofNat_lt hlt63
    have hidx : (0 + Int64.ofNat k).toInt.toNat = k := by omega
    rw [List.forIn_cons]
    rw [Hiss.get_of_bounds a (0 + Int64.ofNat k) (by omega) (by omega)]
    rw [Hiss.get_of_bounds b (0 + Int64.ofNat k) (by omega) (by omega)]
    simp only [hidx, bind, Except.bind, pure, Except.pure]
    have ha_bang : a[k]! = a[k]'hka := by simp [getElem!_pos a k hka]
    have hb_bang : b[k]! = b[k]'hkb := by simp [getElem!_pos b k hkb]
    by_cases hne : (ascii_lower_byte (a[k]'hka) != ascii_lower_byte (b[k]'hkb)) = true
    · simp [hne, ha_bang, hb_bang, List.any_cons]
    · have hf : (ascii_lower_byte (a[k]'hka) != ascii_lower_byte (b[k]'hkb)) = false :=
        Bool.eq_false_iff.mpr hne
      simp only [hf, Bool.false_eq_true, ↓reduceIte, ha_bang, hb_bang, List.any_cons, Bool.false_or]
      exact ih (fun j hj => hres j (by simp [hj])) hrest63

private theorem ascii_eq_ignore_case_eval (a b : Array UInt8)
    (ha : a.size < 2 ^ 63) (hb : b.size < 2 ^ 63) (hsz : a.size = b.size) :
    ascii_eq_ignore_case a b =
      .ok (!(List.range' 0 a.size).any (fun k => ascii_lower_byte a[k]! != ascii_lower_byte b[k]!)) := by
  have hlen_a : (Hiss.len a).toInt = (a.size : Int) := int64_toInt_ofNat_lt ha
  have heq_len : (Hiss.len a == Hiss.len b) = true := by simp [Hiss.len, hsz]
  have hrc : Hiss.rangeCount 0 (Hiss.len a) = a.size := by
    unfold Hiss.rangeCount
    have hz : (0 : Int64).toInt = 0 := by decide
    rw [hz, hlen_a]; split <;> omega
  have hres : ∀ k ∈ List.range' 0 a.size, k < a.size ∧ k < b.size := by
    intro k hk; rw [List.mem_range'] at hk; omega
  have hlt63 : (List.range' 0 a.size).all (fun k => decide (k < 2 ^ 63)) = true := by
    rw [List.all_eq_true]; intro k hk; rw [List.mem_range'] at hk; exact decide_eq_true (by omega)
  unfold ascii_eq_ignore_case
  simp only [heq_len, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrc]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.start, Std.Legacy.Range.size, Std.Legacy.Range.step,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [ascii_eq_list_spec a b (List.range' 0 a.size) hres hlt63]
  cases (List.range' 0 a.size).any (fun k => ascii_lower_byte a[k]! != ascii_lower_byte b[k]!) <;>
    simp [bind, Except.bind, pure, Except.pure]

theorem ascii_eq_ignore_case_iff (a b : Array UInt8)
    (ha : a.size < 2 ^ 63) (hb : b.size < 2 ^ 63) :
    ascii_eq_ignore_case a b = .ok true ↔
      ∃ (hsz : a.size = b.size),
        ∀ (i : Nat) (hi : i < a.size),
          ascii_lower_byte (a[i]'hi) = ascii_lower_byte (b[i]'(by omega)) := by
  by_cases hsz : a.size = b.size
  · rw [ascii_eq_ignore_case_eval a b ha hb hsz]
    simp only [Except.ok.injEq, Bool.not_eq_true', List.any_eq_false,
      Bool.not_eq_true, bne_eq_false_iff_eq]
    constructor
    · intro hall
      refine ⟨hsz, fun i hi => ?_⟩
      have h := hall i (List.mem_range'.mpr ⟨i, hi, by omega⟩)
      have hbi : i < b.size := by omega
      rw [getElem!_pos a i hi, getElem!_pos b i hbi] at h
      exact h
    · intro ⟨_, hall⟩ i hi_mem
      rw [List.mem_range'] at hi_mem
      have hi : i < a.size := by omega
      have hbi : i < b.size := by omega
      rw [getElem!_pos a i hi, getElem!_pos b i hbi]
      exact hall i hi
  · constructor
    · intro h
      rw [ascii_eq_ignore_case_len_mismatch a b hsz ha hb] at h
      cases h
    · intro ⟨h, _⟩; exact absurd h hsz

theorem ascii_eq_ignore_case_refl (a : Array UInt8) (ha : a.size < 2 ^ 63) :
    ascii_eq_ignore_case a a = .ok true :=
  (ascii_eq_ignore_case_iff a a ha ha).mpr ⟨rfl, fun _ _ => rfl⟩

theorem ascii_eq_ignore_case_eq_true (a b : Array UInt8)
    (ha : a.size < 2 ^ 63) (hb : b.size < 2 ^ 63)
    (hsz : a.size = b.size)
    (h : ∀ (i : Nat) (hi : i < a.size),
      ascii_lower_byte (a[i]'hi) = ascii_lower_byte (b[i]'(by omega))) :
    ascii_eq_ignore_case a b = .ok true :=
  (ascii_eq_ignore_case_iff a b ha hb).mpr ⟨hsz, h⟩

theorem ascii_eq_ignore_case_symm (a b : Array UInt8)
    (ha : a.size < 2 ^ 63) (hb : b.size < 2 ^ 63) :
    ascii_eq_ignore_case a b = ascii_eq_ignore_case b a := by
  by_cases hsz : a.size = b.size
  · rw [ascii_eq_ignore_case_eval a b ha hb hsz, ascii_eq_ignore_case_eval b a hb ha hsz.symm, hsz]
    refine congrArg (fun f => (Except.ok (!(List.range' 0 b.size).any f) : Res Bool)) ?_
    funext k
    by_cases h : ascii_lower_byte a[k]! = ascii_lower_byte b[k]!
    · simp [bne, h]
    · simp only [bne]
      rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
  · rw [ascii_eq_ignore_case_len_mismatch a b hsz ha hb,
        ascii_eq_ignore_case_len_mismatch b a (Ne.symm hsz) hb ha]

end HissAnserProofs.Utf8Props
