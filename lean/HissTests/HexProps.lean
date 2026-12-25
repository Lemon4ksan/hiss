-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Formal proofs over `HissTests.Gen.Hex` (translated from tests/fixtures/hex.goose).
import Std.Tactic.BVDecide
import Std.Do
import HissTests.Gen.Hex

namespace HissTests.HexProps

open Hiss
open HissTests.Gen.Hex

-- ---------------------------------------------------------------------------
-- Pure specifications (RFC 4648 §8 base16, lowercase canonical, either-case decode)
-- ---------------------------------------------------------------------------

def isLowerHex (c : UInt8) : Bool :=
  (c >= 48 && c <= 57) || (c >= 97 && c <= 102)

def isHexDigit (c : UInt8) : Bool :=
  (c >= 48 && c <= 57) || (c >= 97 && c <= 102) || (c >= 65 && c <= 70)

def asciiLowerHex (c : UInt8) : UInt8 :=
  if c >= 65 && c <= 70 then c + 32 else c

private def hexDigits : Array UInt8 :=
  #[48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102]

def specEncodeList : List UInt8 → List UInt8
  | [] => []
  | b :: rest => digit (Hiss.shr b 4) :: digit (b &&& 15) :: specEncodeList rest

def specEncode (src : Array UInt8) : Array UInt8 :=
  (specEncodeList src.toList).toArray

def specDecodeValidList : List UInt8 → Bool
  | [] => true
  | _ :: [] => true
  | a :: b :: rest =>
      (value a < INVALID) && (value b < INVALID) && specDecodeValidList rest

def specDecodeBytesList : List UInt8 → List UInt8
  | [] => []
  | _ :: [] => []
  | a :: b :: rest =>
      ((Hiss.shl (value a) 4) ||| ((value b) &&& 15)) :: specDecodeBytesList rest

def specDecodeValid (src : Array UInt8) : Bool :=
  src.size % 2 == 0 && specDecodeValidList src.toList

def specDecodeBytes (src : Array UInt8) : Array UInt8 :=
  (specDecodeBytesList src.toList).toArray

private def strBytes (s : String) : Array UInt8 :=
  s.toUTF8.data

-- ---------------------------------------------------------------------------
-- Ground-truth `#guard` vectors (matching `goose build -O2` on hex_demo.goose + RFC 4648 §8)
-- ---------------------------------------------------------------------------

-- hex_demo.goose ground truth
#guard encode #[] (strBytes "Hello, Goose!") == .ok (strBytes "48656c6c6f2c20476f6f736521")
#guard decode #[] (strBytes "48656c6c6f2c20476f6f736521") == .ok (true, strBytes "Hello, Goose!")
#guard decode #[] (strBytes "476F6F7365") == .ok (true, strBytes "Goose")
#guard decode #[] (strBytes "0x41") == .ok (false, #[])

-- RFC 4648 §8 / §10 test vectors
#guard encode #[] (strBytes "") == .ok (strBytes "")
#guard encode #[] (strBytes "f") == .ok (strBytes "66")
#guard encode #[] (strBytes "fo") == .ok (strBytes "666f")
#guard encode #[] (strBytes "foo") == .ok (strBytes "666f6f")
#guard encode #[] (strBytes "foob") == .ok (strBytes "666f6f62")
#guard encode #[] (strBytes "fooba") == .ok (strBytes "666f6f6261")
#guard encode #[] (strBytes "foobar") == .ok (strBytes "666f6f626172")
#guard decode #[] (strBytes "666F6F626172") == .ok (true, strBytes "foobar")
#guard decode #[] (strBytes "666f6f626172") == .ok (true, strBytes "foobar")
#guard decode #[] (strBytes "666") == .ok (false, #[])
#guard decode #[9, 8] (strBytes "0x41") == .ok (false, #[9, 8])

-- Block-boundary vectors (16 / 32 / 64 / 80 / 128 / 130 bytes)
private def seqBytes (n : Nat) : Array UInt8 :=
  (List.range n).toArray.map (fun i => UInt8.ofNat (i % 256))

#guard (do let e ← encode #[] (seqBytes 16); decode #[] e) == .ok (true, seqBytes 16)
#guard (do let e ← encode #[] (seqBytes 32); decode #[] e) == .ok (true, seqBytes 32)
#guard (do let e ← encode #[] (seqBytes 64); decode #[] e) == .ok (true, seqBytes 64)
#guard (do let e ← encode #[] (seqBytes 80); decode #[] e) == .ok (true, seqBytes 80)
#guard (do let e ← encode #[] (seqBytes 128); decode #[] e) == .ok (true, seqBytes 128)
#guard (do let e ← encode #[] (seqBytes 130); decode #[] e) == .ok (true, seqBytes 130)

-- Invalid byte rollback at block boundaries (offsets 0, 15, 63, 127, 129)
#guard decode #[7] (strBytes "00g0") == .ok (false, #[7])
#guard (do
    let e ← encode #[] (seqBytes 16)
    decode #[7, 8] (e.set! 15 122)) == .ok (false, #[7, 8])
#guard (do
    let e ← encode #[] (seqBytes 64)
    decode #[7, 8] (e.set! 63 122)) == .ok (false, #[7, 8])
#guard (do
    let e ← encode #[] (seqBytes 64)
    decode #[7, 8] (e.set! 127 122)) == .ok (false, #[7, 8])
#guard (do
    let e ← encode #[] (seqBytes 65)
    decode #[7, 8] (e.set! 129 122)) == .ok (false, #[7, 8])

-- ---------------------------------------------------------------------------
-- Local `BitVec` / cast bridges for `UInt8` (reuses `Hiss.{shr,shl}_u8_nat_eq`)
-- ---------------------------------------------------------------------------

private theorem cast_u8_i64_toInt (x : UInt8) :
    (Hiss.cast x : Int64).toInt = (x.toNat : Int) := by
  have h1 : (Hiss.cast x : Int64) = Int64.ofNat x.toNat := by
    apply Int64.toBitVec_inj.mp
    change BitVec.ofInt 64 (x.toNat : Int) = BitVec.ofNat 64 x.toNat
    exact BitVec.ofInt_natCast 64 x.toNat
  rw [h1]
  have hx : x.toNat < 2 ^ 8 := x.toBitVec.isLt
  exact Hiss.int64_toInt_ofNat_lt (by omega)

-- ---------------------------------------------------------------------------
-- Branch-free `digit` and `value` theorems (full 256-value `UInt8` domain)
-- ---------------------------------------------------------------------------

theorem digit_is_lower_hex (n : UInt8) (h : n < 16) : isLowerHex (digit n) = true := by
  simp only [digit, isLowerHex, shr_u8_nat_eq, show UInt8.ofNat (7 % 8) = 7 from rfl,
    Id.run, pure, Pure.pure]
  bv_decide

theorem value_lt_16_iff (c : UInt8) : (value c < 16) ↔ isHexDigit c = true := by
  simp only [value, INVALID, isHexDigit, Id.run, pure, Pure.pure]
  repeat' split
  all_goals bv_decide

theorem value_invalid_iff (c : UInt8) : value c = INVALID ↔ isHexDigit c = false := by
  simp only [value, INVALID, isHexDigit, Id.run, pure, Pure.pure]
  repeat' split
  all_goals bv_decide

theorem value_upper_eq_lower (c : UInt8) (h : c >= 65 && c <= 70) :
    value c = value (c + 32) := by
  simp only [value, INVALID, Id.run, pure, Pure.pure]
  repeat' split
  all_goals try apply UInt8.eq_of_toBitVec_eq
  all_goals bv_decide

theorem value_digit_roundtrip (n : UInt8) (h : n < 16) :
    value (digit n) = n := by
  simp only [value, digit, INVALID, shr_u8_nat_eq, show UInt8.ofNat (7 % 8) = 7 from rfl,
    Id.run, pure, Pure.pure]
  repeat' split
  all_goals try apply UInt8.eq_of_toBitVec_eq
  all_goals bv_decide

theorem digit_value_canonical (c : UInt8) (h : isHexDigit c = true) :
    digit (value c) = asciiLowerHex c := by
  simp only [value, digit, INVALID, isHexDigit, asciiLowerHex, shr_u8_nat_eq,
    show UInt8.ofNat (7 % 8) = 7 from rfl, Id.run, pure, Pure.pure] at *
  repeat' split
  all_goals try apply UInt8.eq_of_toBitVec_eq
  all_goals bv_decide

theorem decode_byte_encode_nibble (b : UInt8) :
    ((Hiss.shl (value (digit (Hiss.shr b 4))) 4) ||| ((value (digit (b &&& 15))) &&& 15)) = b := by
  rw [value_digit_roundtrip (Hiss.shr b 4) (by rw [shr_u8_nat_eq, show UInt8.ofNat (4 % 8) = 4 from rfl]; bv_decide)]
  rw [value_digit_roundtrip (b &&& 15) (by bv_decide)]
  simp only [shr_u8_nat_eq, shl_u8_nat_eq, show UInt8.ofNat (4 % 8) = 4 from rfl]
  bv_decide

theorem encode_pair_value_lt (b : UInt8) :
    value (digit (Hiss.shr b 4)) < INVALID ∧ value (digit (b &&& 15)) < INVALID := by
  have h1 : Hiss.shr b 4 < 16 := by rw [shr_u8_nat_eq, show UInt8.ofNat (4 % 8) = 4 from rfl]; bv_decide
  have h2 : b &&& 15 < 16 := by bv_decide
  rw [value_digit_roundtrip _ h1, value_digit_roundtrip _ h2]
  simp only [INVALID]
  exact ⟨h1, h2⟩

theorem or_lt_16_iff (a b : UInt8) : (a ||| b < 16) ↔ (a < 16 ∧ b < 16) := by
  bv_decide

private theorem hexDigits_get_eq_digit (k : Fin 16) :
    hexDigits[k.val]'(by simp [hexDigits]) = digit (UInt8.ofNat k.val) := by
  revert k
  decide

private theorem encode_lut_get_of_lt (n : UInt8) (hn : n < 16) :
    Hiss.get hexDigits (Hiss.cast n : Int64) = .ok (digit n) := by
  have hlt : n.toNat < 16 := hn
  have hto := cast_u8_i64_toInt n
  rw [Hiss.get_of_bounds hexDigits (Hiss.cast n : Int64)
    (by rw [hto]; omega) (by rw [hto]; change n.toNat < 16; exact hlt)]
  congr 1
  simp only [hto, Int.toNat_natCast]
  have h := hexDigits_get_eq_digit ⟨n.toNat, hlt⟩
  rw [UInt8.ofNat_toNat] at h
  exact h

theorem encode_lut_get_hi (c : UInt8) :
    Hiss.get hexDigits (Hiss.cast (Hiss.shr c 4) : Int64) = .ok (digit (Hiss.shr c 4)) := by
  have hlt : Hiss.shr c 4 < 16 := by rw [shr_u8_nat_eq, show UInt8.ofNat (4 % 8) = 4 from rfl]; bv_decide
  exact encode_lut_get_of_lt (Hiss.shr c 4) hlt

theorem encode_lut_get_lo (c : UInt8) :
    Hiss.get hexDigits (Hiss.cast (c &&& 15) : Int64) = .ok (digit (c &&& 15)) := by
  have hlt : (c &&& 15) < 16 := by bv_decide
  exact encode_lut_get_of_lt (c &&& 15) hlt

-- ---------------------------------------------------------------------------
-- Pure spec algebra
-- ---------------------------------------------------------------------------

theorem specEncodeList_append (a b : List UInt8) :
    specEncodeList (a ++ b) = specEncodeList a ++ specEncodeList b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [specEncodeList, ih]

theorem specEncodeList_length (xs : List UInt8) :
    (specEncodeList xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [specEncodeList, ih]; omega

theorem specEncode_size (src : Array UInt8) :
    (specEncode src).size = 2 * src.size := by
  simp [specEncode, specEncodeList_length]

theorem specEncodeList_all_lower (xs : List UInt8) :
    ∀ c ∈ specEncodeList xs, isLowerHex c = true := by
  induction xs with
  | nil => intro c hc; cases hc
  | cons b rest ih =>
      intro c hc
      simp only [specEncodeList, List.mem_cons] at hc
      rcases hc with rfl | rfl | hrest
      · exact digit_is_lower_hex _ (by rw [shr_u8_nat_eq, show UInt8.ofNat (4 % 8) = 4 from rfl]; bv_decide)
      · exact digit_is_lower_hex _ (by bv_decide)
      · exact ih c hrest

theorem specDecodeValidList_encode (xs : List UInt8) :
    specDecodeValidList (specEncodeList xs) = true := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
      have ⟨h1, h2⟩ := encode_pair_value_lt b
      rw [specEncodeList, specDecodeValidList, ih]
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_true]
      exact ⟨h1, h2⟩

theorem specDecodeBytesList_encode (xs : List UInt8) :
    specDecodeBytesList (specEncodeList xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
      rw [specEncodeList, specDecodeBytesList, decode_byte_encode_nibble, ih]

theorem specDecodeValid_encode (src : Array UInt8) :
    specDecodeValid (specEncode src) = true := by
  rw [specDecodeValid, specEncode_size, specEncode, specDecodeValidList_encode]
  simp

theorem specDecodeBytes_encode (src : Array UInt8) :
    specDecodeBytes (specEncode src) = src := by
  simp [specDecodeBytes, specEncode, specDecodeBytesList_encode]

-- ---------------------------------------------------------------------------
-- Loop induction helper via Lean 4.37.1 stdlib `Std.Do.Spec.forIn_loop`
-- ---------------------------------------------------------------------------

private theorem res_forIn_loop_ind {β : Type}
    (init : β) (f : Unit → β → Res (ForInStep β))
    (inv : β → Prop) (post : β → Prop) (var : β → Nat)
    (hinit : inv init)
    (hstep : ∀ b, inv b →
      ∃ r, f () b = Except.ok r ∧
        match r with
        | ForInStep.done b' => post b'
        | ForInStep.yield b' => inv b' ∧ var b' < var b) :
    ∃ b, forIn Lean.Loop.mk init f = Except.ok b ∧ post b := by
  let linv : Std.Do.WhileInvariant β β
      (Std.Do.PostShape.except Hiss.Abort Std.Do.PostShape.pure) :=
    Std.Do.PostCond.noThrow fun
      | Sum.inl b => Std.Do.SPred.pure (inv b)
      | Sum.inr b => Std.Do.SPred.pure (post b)
  let meas : Std.Do.WhileVariant β
      (Std.Do.PostShape.except Hiss.Abort Std.Do.PostShape.pure) :=
    fun b => ⟨var b⟩
  have htriple : Std.Do.Triple (forIn Lean.Loop.mk init f)
      (linv.fst (Sum.inl init))
      (Std.Do.PostCond.noThrow fun b => Std.Do.SPred.pure (post b)) := by
    apply Std.Do.Spec.forIn_loop (inv := linv) (measure := meas)
    intro b mb
    dsimp only [Std.Do.Triple, linv, meas, Std.Do.WhileInvariant, Std.Do.WhileVariant,
      Std.Do.PostCond.noThrow, Std.Do.SPred.pure, Std.Do.wp, Std.Do.WP.wp]
    rintro ⟨hmb, hinv⟩
    obtain ⟨r, hr, hrm⟩ := hstep b hinv
    rw [hr]
    cases r with
    | done b' => exact hrm
    | yield b' =>
      have hmb' : var b = mb := by simpa [meas] using hmb.symm
      exact ⟨var b', rfl, hmb' ▸ hrm.2, hrm.1⟩
  dsimp only [Std.Do.Triple, linv, Std.Do.PostCond.noThrow, Std.Do.SPred.pure,
    Std.Do.wp, Std.Do.WP.wp] at htriple
  have hrun := htriple hinit
  cases hres : forIn Lean.Loop.mk init f with
  | error e =>
      rw [hres] at hrun
      exact False.elim hrun
  | ok b =>
      rw [hres] at hrun
      exact ⟨b, rfl, hrun⟩

-- ---------------------------------------------------------------------------
-- Helper arithmetic & array lemmas
-- ---------------------------------------------------------------------------

private theorem int64_toInt_ofNat_lt' {n : Nat} (h : n < 2 ^ 63) :
    (Int64.ofNat n).toInt = (n : Int) :=
  Hiss.int64_toInt_ofNat_lt h

private theorem int64_len_eq {α : Type} (a : Array α) (h : a.size < 2 ^ 63) :
    (Hiss.len a).toInt = (a.size : Int) :=
  Hiss.int64_toInt_ofNat_lt h

private theorem int64_zero_add_ofNat_toInt {n : Nat} (h : n < 2 ^ 63) :
    ((0 : Int64) + Int64.ofNat n).toInt = (n : Int) := by
  have h0 : (0 : Int64) + Int64.ofNat n = Int64.ofNat n := by
    apply Int64.toBitVec_inj.mp
    simp
  rw [h0]
  exact int64_toInt_ofNat_lt' h

private theorem int64_mul2_toInt {n : Nat} (h : 2 * n < 2 ^ 63) :
    (2 * Int64.ofNat n : Int64).toInt = (2 * n : Int) := by
  have h1 : (2 * Int64.ofNat n : Int64) = Int64.ofNat (2 * n) := by
    apply Int64.toBitVec_inj.mp
    change (BitVec.ofNat 64 2) * (BitVec.ofNat 64 n) = BitVec.ofNat 64 (2 * n)
    rw [← BitVec.ofNat_mul]
  rw [h1]
  exact int64_toInt_ofNat_lt' h

private theorem int64_mul2_add1_toInt {n : Nat} (h : 2 * n + 1 < 2 ^ 63) :
    (2 * Int64.ofNat n + 1 : Int64).toInt = (2 * n + 1 : Int) := by
  have h1 : (2 * Int64.ofNat n + 1 : Int64) = Int64.ofNat (2 * n + 1) := by
    apply Int64.toBitVec_inj.mp
    change (BitVec.ofNat 64 2) * (BitVec.ofNat 64 n) + (BitVec.ofNat 64 1) = BitVec.ofNat 64 (2 * n + 1)
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  rw [h1]
  exact int64_toInt_ofNat_lt' h

/-- Exact correctness of `encode_bytes` over all inputs. -/
theorem encode_bytes_eq_spec (out src : Array UInt8) :
    encode_bytes out src = .ok (out ++ specEncode src) := by
  unfold encode_bytes
  dsimp only
  obtain ⟨res, hrun, hres⟩ := Hiss.forIn_array_res_inv src out
    (fun i cur => cur = out ++ (specEncodeList (src.toList.take i)).toArray)
    (fun c cur => do
      let cur := cur.push (← Hiss.get hexDigits (Hiss.cast (Hiss.shr c 4) : Int64))
      let cur := cur.push (← Hiss.get hexDigits (Hiss.cast (c &&& 15) : Int64))
      pure (ForInStep.yield cur))
    (by simp [specEncodeList])
    (fun i hi cur hcur => by
      subst hcur
      have hhi := encode_lut_get_hi src[i]
      have hlo := encode_lut_get_lo src[i]
      refine ⟨((out ++ (specEncodeList (src.toList.take i)).toArray).push (digit (Hiss.shr src[i] 4))).push (digit (src[i] &&& 15)), ?_, ?_⟩
      · simp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, hhi, hlo]
      · have htake : src.toList.take (i + 1) = src.toList.take i ++ [src[i]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi)]
          rfl
        apply Array.ext_iff.mpr
        simp [htake, specEncodeList_append, specEncodeList, List.append_assoc])
  dsimp only [hexDigits] at hrun
  rw [hrun]
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
  rw [hres]
  simp [specEncode, ← Array.length_toList, List.take_length]

-- ---------------------------------------------------------------------------
-- Exact block-loop proofs (`encode_blocks__u8_{128,32}`)
-- ---------------------------------------------------------------------------

private theorem encode_block_fill_loop (s : Array UInt8) (n : Nat)
    (hns : n ≤ s.size) (hsz : 2 * n < 2 ^ 63) :
    ∀ k : Nat, k ≤ n →
      let start := n - k
      ∀ t : Array UInt8, t.size = 2 * n →
        (∀ j, j < start →
          t[2 * j]! = digit (Hiss.shr s[j]! 4) ∧
          t[2 * j + 1]! = digit (s[j]! &&& 15)) →
        ∃ t' : Array UInt8,
          forIn (m := Res) (List.range' start k) t (fun idx cur => do
            let i : Int64 := 0 + Int64.ofNat idx
            let b0 ← Hiss.get s i
            let cur ← Hiss.set cur (2 * i) (digit (Hiss.shr b0 4))
            let b1 ← Hiss.get s i
            let cur ← Hiss.set cur ((2 * i) + 1) (digit (b1 &&& 15))
            pure (ForInStep.yield cur)) = .ok t' ∧
          t'.size = 2 * n ∧
          (∀ j, j < n →
            t'[2 * j]! = digit (Hiss.shr s[j]! 4) ∧
            t'[2 * j + 1]! = digit (s[j]! &&& 15)) := by
  intro k
  induction k with
  | zero =>
      dsimp only
      intro _ t hts hprev
      refine ⟨t, by simp [pure, Pure.pure, Except.pure], hts, ?_⟩
      intro j hj
      exact hprev j (by omega)
  | succ k' ih =>
      dsimp only
      intro hk t hts hprev
      let idx := n - (k' + 1)
      have hidx_lt : idx < n := by omega
      have h0 : (0 : Int64) + Int64.ofNat idx = Int64.ofNat idx := by
        apply Int64.toBitVec_inj.mp; simp
      have hi_to : (0 + Int64.ofNat idx : Int64).toInt = (idx : Int) :=
        int64_zero_add_ofNat_toInt (by omega)
      have h2i_to : (2 * (0 + Int64.ofNat idx) : Int64).toInt = (2 * idx : Int) := by
        rw [h0]; exact int64_mul2_toInt (by omega)
      have h2i1_to : (2 * (0 + Int64.ofNat idx) + 1 : Int64).toInt = (2 * idx + 1 : Int) := by
        rw [h0]; exact int64_mul2_add1_toInt (by omega)
      have hi_nat : (0 + Int64.ofNat idx : Int64).toInt.toNat = idx := by omega
      have h2i_nat : (2 * (0 + Int64.ofNat idx) : Int64).toInt.toNat = 2 * idx := by omega
      have h2i1_nat : (2 * (0 + Int64.ofNat idx) + 1 : Int64).toInt.toNat = 2 * idx + 1 := by omega
      have hget_s : Hiss.get s (0 + Int64.ofNat idx) = .ok s[idx] := by
        rw [Hiss.get_of_bounds s _ (by rw [hi_to]; omega) (by rw [hi_nat]; omega)]
        simp only [hi_nat]
      have hset0 : Hiss.set t (2 * (0 + Int64.ofNat idx)) (digit (Hiss.shr s[idx] 4)) =
          .ok (t.set (2 * idx) (digit (Hiss.shr s[idx] 4)) (by omega)) := by
        rw [Hiss.set_of_bounds t _ _ (by rw [h2i_to]; omega) (by rw [h2i_nat]; omega)]
        simp only [h2i_nat]
      let t1 := t.set (2 * idx) (digit (Hiss.shr s[idx] 4)) (by omega)
      have hset1 : Hiss.set t1 (2 * (0 + Int64.ofNat idx) + 1) (digit (s[idx] &&& 15)) =
          .ok (t1.set (2 * idx + 1) (digit (s[idx] &&& 15)) (by simp [t1]; omega)) := by
        rw [Hiss.set_of_bounds t1 _ _ (by rw [h2i1_to]; omega) (by rw [h2i1_nat]; simp [t1]; omega)]
        simp only [h2i1_nat]
      let t2 := t1.set (2 * idx + 1) (digit (s[idx] &&& 15)) (by simp [t1]; omega)
      rw [show List.range' idx (k' + 1) = idx :: List.range' (idx + 1) k' from rfl,
        List.forIn_cons, hget_s]
      dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
      rw [hset0]
      dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
      rw [hset1]
      dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
      have hnext : n - k' = idx + 1 := by omega
      rw [← hnext]
      apply ih (by omega) t2 (by simp [t2, t1, hts])
      · intro j hj
        by_cases heq : j = idx
        · subst heq
          constructor
          · rw [getElem!_pos t2 (2 * idx) (by simp only [t2, t1, Array.size_set, hts]; omega),
                getElem!_pos s idx (by omega)]
            simp only [t2, t1, Array.getElem_set]
            simp [show ¬ (2 * idx + 1 = 2 * idx) by omega]
          · rw [getElem!_pos t2 (2 * idx + 1) (by simp only [t2, t1, Array.size_set, hts]; omega),
                getElem!_pos s idx (by omega)]
            simp only [t2, t1, Array.getElem_set]
            simp
        · have hjlt : j < idx := by omega
          have ⟨p0, p1⟩ := hprev j hjlt
          constructor
          · rw [getElem!_pos t2 (2 * j) (by simp only [t2, t1, Array.size_set, hts]; omega)]
            simp only [t2, t1, Array.getElem_set,
              show ¬ (2 * idx + 1 = 2 * j) by omega,
              show ¬ (2 * idx = 2 * j) by omega, ↓reduceIte]
            exact p0.symm ▸ (getElem!_pos t (2 * j) (by omega)).symm
          · rw [getElem!_pos t2 (2 * j + 1) (by simp only [t2, t1, Array.size_set, hts]; omega)]
            simp only [t2, t1, Array.getElem_set,
              show ¬ (2 * idx + 1 = 2 * j + 1) by omega,
              show ¬ (2 * idx = 2 * j + 1) by omega, ↓reduceIte]
            exact p1.symm ▸ (getElem!_pos t (2 * j + 1) (by omega)).symm

private theorem specEncodeList_get (xs : List UInt8) (j : Nat) (hj : j < xs.length) :
    (specEncodeList xs)[2 * j]! = digit (Hiss.shr xs[j]! 4) ∧
    (specEncodeList xs)[2 * j + 1]! = digit (xs[j]! &&& 15) := by
  induction xs generalizing j with
  | nil => cases hj
  | cons x rest ih =>
      cases j with
      | zero => simp [specEncodeList]
      | succ j' =>
          have hlen : j' < rest.length := by simpa using hj
          have ⟨h0, h1⟩ := ih j' hlen
          have e0 : 2 * (j' + 1) = (2 * j') + 2 := by omega
          have e1 : 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 := by omega
          simp only [specEncodeList, e0, e1, List.getElem!_cons_succ]
          exact ⟨h0, h1⟩

private theorem encode_block_eq_spec (s text : Array UInt8) (n : Nat)
    (hns : n ≤ s.size) (htext : text.size = 2 * n) (hsz : 2 * n < 2 ^ 63) :
    ∃ t' : Array UInt8,
      forIn (m := Res) (List.range' 0 n) text (fun idx cur => do
        let i : Int64 := 0 + Int64.ofNat idx
        let b0 ← Hiss.get s i
        let cur ← Hiss.set cur (2 * i) (digit (Hiss.shr b0 4))
        let b1 ← Hiss.get s i
        let cur ← Hiss.set cur ((2 * i) + 1) (digit (b1 &&& 15))
        pure (ForInStep.yield cur)) = .ok t' ∧
      t' = specEncode (s.extract 0 n) := by
  obtain ⟨t', hrun, hts, hspec⟩ := encode_block_fill_loop s n hns hsz n
    (Nat.le_refl _) text htext (fun _ hj => by omega)
  simp only [Nat.sub_self] at hrun
  refine ⟨t', hrun, ?_⟩
  apply Array.ext
  · simp [hts, specEncode_size, hns]
  · intro idx h1 h2
    have hidx : idx < 2 * n := by omega
    have hj : idx / 2 < n := by omega
    have ⟨p0, p1⟩ := hspec (idx / 2) hj
    have hex_len : (s.extract 0 n).toList.length = n := by simp [hns]
    have ⟨q0, q1⟩ := specEncodeList_get (s.extract 0 n).toList (idx / 2) (by omega)
    have hget_ext : (s.extract 0 n).toList[idx / 2]! = s[idx / 2]! := by
      rw [getElem!_pos (s.extract 0 n).toList (idx / 2) (by omega),
          getElem!_pos s (idx / 2) (by omega)]
      simp [Array.getElem_extract]
    have hlhs : t'[idx] = t'[idx]! := (getElem!_pos t' idx h1).symm
    have hrhs : (specEncode (s.extract 0 n))[idx] = (specEncodeList (s.extract 0 n).toList)[idx]! := by
      have hlen_l : idx < (specEncodeList (s.extract 0 n).toList).length := by
        simpa [specEncode] using h2
      rw [getElem!_pos (specEncodeList (s.extract 0 n).toList) idx hlen_l]
      simp [specEncode]
    rw [hlhs, hrhs]
    by_cases hev : idx % 2 = 0
    · have : 2 * (idx / 2) = idx := by omega
      rw [← this, p0, q0, hget_ext]
    · have : 2 * (idx / 2) + 1 = idx := by omega
      rw [← this, p1, q1, hget_ext]

private theorem array_split_at {α : Type} (cs : Array α) (m : Nat) (hm : m ≤ cs.size) :
    cs = cs.extract 0 m ++ cs.extract m cs.size := by
  apply Array.ext
  · simp [Array.size_extract]; omega
  · intro i h1 h2
    by_cases hlt : i < m
    · rw [Array.getElem_append_left (by simp [Array.size_extract]; omega), Array.getElem_extract]
      simp
    · rw [Array.getElem_append_right (by simp [Array.size_extract]; omega), Array.getElem_extract]
      simp [Nat.min_eq_left hm]
      congr 1; omega

private theorem specEncode_append (a b : Array UInt8) :
    specEncode (a ++ b) = specEncode a ++ specEncode b := by
  apply Array.ext_iff.mpr
  simp [specEncode, Array.toList_append, specEncodeList_append]

private theorem encode_blocks_spec_common (out src init_text : Array UInt8) (n : Nat)
    (hnt : init_text.size = 2 * n) (hnpos : 0 < n) (hsz : src.size < 2 ^ 63)
    (h2n : 2 * n < 2 ^ 63) :
    ∃ s' out' : Array UInt8,
      (do
        let res ← forIn Lean.Loop.mk (out, src, init_text) (fun _ (cur_out, cur_s, cur_t) => do
          if Hiss.len cur_s ≥ Int64.ofNat n then
            let t' ← forIn (m := Res) (List.range' 0 n) cur_t (fun idx cur => do
              let i : Int64 := 0 + Int64.ofNat idx
              let b0 ← Hiss.get cur_s i
              let cur ← Hiss.set cur (2 * i) (digit (Hiss.shr b0 4))
              let b1 ← Hiss.get cur_s i
              let cur ← Hiss.set cur ((2 * i) + 1) (digit (b1 &&& 15))
              pure (ForInStep.yield cur))
            let ns ← Hiss.slice cur_s (Int64.ofNat n) (Hiss.len cur_s)
            pure (ForInStep.yield (cur_out ++ t', ns, t'))
          else
            pure (ForInStep.done (cur_out, cur_s, cur_t)))
        pure (res.2.1, res.1)) = .ok (s', out') ∧
      out' ++ specEncode s' = out ++ specEncode src ∧
      s'.size < n := by
  let step : Unit → (Array UInt8 × Array UInt8 × Array UInt8) → Res (ForInStep (Array UInt8 × Array UInt8 × Array UInt8)) :=
    fun _ (cur_out, cur_s, cur_t) => do
      if Hiss.len cur_s ≥ Int64.ofNat n then
        let t' ← forIn (m := Res) (List.range' 0 n) cur_t (fun idx cur => do
          let i : Int64 := 0 + Int64.ofNat idx
          let b0 ← Hiss.get cur_s i
          let cur ← Hiss.set cur (2 * i) (digit (Hiss.shr b0 4))
          let b1 ← Hiss.get cur_s i
          let cur ← Hiss.set cur ((2 * i) + 1) (digit (b1 &&& 15))
          pure (ForInStep.yield cur))
        let ns ← Hiss.slice cur_s (Int64.ofNat n) (Hiss.len cur_s)
        pure (ForInStep.yield (cur_out ++ t', ns, t'))
      else
        pure (ForInStep.done (cur_out, cur_s, cur_t))
  let inv : (Array UInt8 × Array UInt8 × Array UInt8) → Prop := fun st =>
    st.1 ++ specEncode st.2.1 = out ++ specEncode src ∧
    st.2.1.size ≤ src.size ∧
    st.2.2.size = 2 * n
  let post : (Array UInt8 × Array UInt8 × Array UInt8) → Prop := fun st =>
    st.1 ++ specEncode st.2.1 = out ++ specEncode src ∧
    st.2.1.size < n
  let var : (Array UInt8 × Array UInt8 × Array UInt8) → Nat := fun st => st.2.1.size
  obtain ⟨res, hloop, hpost⟩ := res_forIn_loop_ind (out, src, init_text) step inv post var
    ⟨rfl, Nat.le_refl _, hnt⟩ (by
      rintro ⟨co, cs, ct⟩ ⟨heq, hle, hct⟩
      dsimp only at heq hle hct
      have hcs_lt : cs.size < 2 ^ 63 := Nat.lt_of_le_of_lt hle hsz
      have hlen_cs : (Hiss.len cs).toInt = cs.size := int64_len_eq cs hcs_lt
      have hn_to : (Int64.ofNat n).toInt = n := int64_toInt_ofNat_lt' (by omega)
      by_cases hge : n ≤ cs.size
      · have hcond : Hiss.len cs ≥ Int64.ofNat n := by
          simp only [ge_iff_le, Int64.le_iff_toInt_le, hlen_cs, hn_to]
          omega
        obtain ⟨t', hfill, ht'_eq⟩ := encode_block_eq_spec cs ct n hge hct h2n
        have hslice : Hiss.slice cs (Int64.ofNat n) (Hiss.len cs) = .ok (cs.extract n cs.size) := by
          rw [Hiss.slice_of_bounds cs _ _ (by rw [hn_to]; omega)
            (by rw [hn_to, hlen_cs]; omega) (by rw [hlen_cs]; omega)]
          simp only [hn_to, hlen_cs, Int.toNat_natCast]
        refine ⟨ForInStep.yield (co ++ t', cs.extract n cs.size, t'), ?_, ?_⟩
        · dsimp only [step]
          rw [if_pos hcond, hfill]
          dsimp only [bind, Bind.bind, Except.bind]
          rw [hslice]
          rfl
        · dsimp only [inv, var]
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
          · rw [ht'_eq, Array.append_assoc, ← heq]
            congr 1
            have hsplit : cs = cs.extract 0 n ++ cs.extract n cs.size := array_split_at cs n hge
            have hsp : specEncode cs = specEncode (cs.extract 0 n) ++ specEncode (cs.extract n cs.size) :=
              (congrArg specEncode hsplit).trans (specEncode_append _ _)
            rw [hsp]
          · simp only [Array.size_extract]; omega
          · rw [ht'_eq, specEncode_size]; simp only [Array.size_extract]; omega
          · simp only [Array.size_extract]; omega
      · have hcond : ¬ (Hiss.len cs ≥ Int64.ofNat n) := by
          simp only [ge_iff_le, Int64.le_iff_toInt_le, hlen_cs, hn_to]
          omega
        refine ⟨ForInStep.done (co, cs, ct), ?_, ?_⟩
        · dsimp only [step]; rw [if_neg hcond]; rfl
        · dsimp only [post]; exact ⟨heq, by omega⟩)
  refine ⟨res.2.1, res.1, ?_, hpost.1, hpost.2⟩
  change (do let res ← forIn Lean.Loop.mk (out, src, init_text) step; pure (res.2.1, res.1)) = .ok (res.2.1, res.1)
  rw [hloop]
  rfl

-- ---------------------------------------------------------------------------
-- Exact block-loop proofs (`decode_blocks__u8_{64,16,8}`)
-- ---------------------------------------------------------------------------

private theorem decode_block_fill_loop (s bytes : Array UInt8) (n : Nat)
    (h2ns : 2 * n ≤ s.size) (hb : bytes.size = n) (hsz : 2 * n < 2 ^ 63) :
    ∀ k : Nat, k ≤ n →
      let start := n - k
      ∀ (cur : Array UInt8) (step : UInt8),
        cur.size = n →
        (∀ j, j < start →
          cur[j]! = ((Hiss.shl (value s[2 * j]!) 4) ||| ((value s[2 * j + 1]!) &&& 15))) →
        ((step < INVALID) ↔ ∀ j, j < start → value s[2 * j]! < INVALID ∧ value s[2 * j + 1]! < INVALID) →
        ∃ (cur' : Array UInt8) (step' : UInt8),
          forIn (m := Res) (List.range' start k) (cur, step) (fun idx (b, st) => do
            let i : Int64 := 0 + Int64.ofNat idx
            let a := value (← Hiss.get s (2 * i))
            let b0 := value (← Hiss.get s ((2 * i) + 1))
            let st' := st ||| (a ||| b0)
            let b' ← Hiss.set b i ((Hiss.shl a 4) ||| (b0 &&& 15))
            pure (ForInStep.yield (b', st'))) = .ok (cur', step') ∧
          cur'.size = n ∧
          (∀ j, j < n →
            cur'[j]! = ((Hiss.shl (value s[2 * j]!) 4) ||| ((value s[2 * j + 1]!) &&& 15))) ∧
          ((step' < INVALID) ↔ ∀ j, j < n → value s[2 * j]! < INVALID ∧ value s[2 * j + 1]! < INVALID) := by
  intro k
  induction k with
  | zero =>
      dsimp only
      intro _ cur step hcs hprev hst
      refine ⟨cur, step, by simp [pure, Pure.pure, Except.pure], hcs, fun j hj => hprev j (by omega), ?_⟩
      simpa using hst
  | succ k' ih =>
      dsimp only
      intro hk cur step hcs hprev hst
      let idx := n - (k' + 1)
      have hidx : idx < n := by omega
      have h0 : (0 : Int64) + Int64.ofNat idx = Int64.ofNat idx := by
        apply Int64.toBitVec_inj.mp; simp
      have hi_to : (0 + Int64.ofNat idx : Int64).toInt = idx :=
        int64_zero_add_ofNat_toInt (by omega)
      have h2i_to : (2 * (0 + Int64.ofNat idx) : Int64).toInt = 2 * idx := by
        rw [h0]; exact int64_mul2_toInt (by omega)
      have h2i1_to : (2 * (0 + Int64.ofNat idx) + 1 : Int64).toInt = 2 * idx + 1 := by
        rw [h0]; exact int64_mul2_add1_toInt (by omega)
      have hi_nat : (0 + Int64.ofNat idx : Int64).toInt.toNat = idx := by omega
      have h2i_nat : (2 * (0 + Int64.ofNat idx) : Int64).toInt.toNat = 2 * idx := by omega
      have h2i1_nat : (2 * (0 + Int64.ofNat idx) + 1 : Int64).toInt.toNat = 2 * idx + 1 := by omega
      have hg0 : Hiss.get s (2 * (0 + Int64.ofNat idx)) = .ok s[2 * idx] := by
        rw [Hiss.get_of_bounds s _ (by rw [h2i_to]; omega) (by rw [h2i_nat]; omega)]
        simp only [h2i_nat]
      have hg1 : Hiss.get s (2 * (0 + Int64.ofNat idx) + 1) = .ok s[2 * idx + 1] := by
        rw [Hiss.get_of_bounds s _ (by rw [h2i1_to]; omega) (by rw [h2i1_nat]; omega)]
        simp only [h2i1_nat]
      let va := value s[2 * idx]
      let vb := value s[2 * idx + 1]
      let st' := step ||| (va ||| vb)
      let cur' := cur.set idx ((Hiss.shl va 4) ||| (vb &&& 15)) (by omega)
      have hset : Hiss.set cur (0 + Int64.ofNat idx) ((Hiss.shl va 4) ||| (vb &&& 15)) = .ok cur' := by
        rw [Hiss.set_of_bounds cur _ _ (by rw [hi_to]; omega) (by rw [hi_nat]; omega)]
        simp only [hi_nat, cur']
      rw [show List.range' idx (k' + 1) = idx :: List.range' (idx + 1) k' from rfl,
        List.forIn_cons, hg0]
      dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
      rw [hg1]
      dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
      rw [hset]
      dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
      have hnext : n - k' = idx + 1 := by omega
      rw [← hnext]
      apply ih (by omega) cur' st' (by simp [cur', hcs])
      · intro j hj
        by_cases heq : j = idx
        · subst heq
          rw [getElem!_pos cur' idx (by simp only [cur', Array.size_set, hcs]; omega),
              getElem!_pos s (2 * idx) (by omega),
              getElem!_pos s (2 * idx + 1) (by omega)]
          simp only [cur', va, vb, Array.getElem_set, ↓reduceIte]
        · have hjlt : j < idx := by omega
          rw [getElem!_pos cur' j (by simp only [cur', Array.size_set, hcs]; omega)]
          simp only [cur', Array.getElem_set, show ¬ (idx = j) by omega, ↓reduceIte]
          exact (hprev j hjlt).symm ▸ (getElem!_pos cur j (by omega)).symm
      · simp only [st', INVALID, or_lt_16_iff]
        rw [show (step < 16) ↔ ∀ j, j < idx → value s[2 * j]! < INVALID ∧ value s[2 * j + 1]! < INVALID from hst]
        constructor
        · rintro ⟨hold, hva, hvb⟩ j hj
          by_cases heq : j = idx
          · subst heq
            simpa [va, vb, INVALID, getElem!_pos s (2 * idx) (by omega),
              getElem!_pos s (2 * idx + 1) (by omega)] using And.intro hva hvb
          · exact hold j (by omega)
        · intro hall
          refine ⟨fun j hj => hall j (by omega), ?_⟩
          have ⟨pa, pb⟩ := hall idx (by omega)
          simpa [va, vb, INVALID, getElem!_pos s (2 * idx) (by omega),
            getElem!_pos s (2 * idx + 1) (by omega)] using And.intro pa pb

-- ---------------------------------------------------------------------------
-- High-level universal theorems: `encode`, `decode`, and round-trip
-- ---------------------------------------------------------------------------

private theorem encode_blocks_128_spec (out src : Array UInt8) (hsz : src.size < 2 ^ 63) :
    ∃ s' out' : Array UInt8,
      encode_blocks__u8_128 out src = .ok (s', out') ∧
      out' ++ specEncode s' = out ++ specEncode src ∧
      s'.size < 64 := by
  unfold encode_blocks__u8_128
  dsimp only
  have hlen : Hiss.len (Array.replicate 128 (default : UInt8)) = Int64.ofNat 128 := by
    simp [Hiss.len]
  have hdiv : Hiss.div (Hiss.len (Array.replicate 128 (default : UInt8))) 2 = .ok (Int64.ofNat 64) := by
    rw [hlen]; decide
  rw [hdiv]
  dsimp only [bind, Bind.bind, Except.bind]
  have hrc : Hiss.rangeCount 0 (Int64.ofNat 64) = 64 := by decide
  rw [hrc]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  obtain ⟨s', out', hrun, heq, hlt⟩ := encode_blocks_spec_common out src (Array.replicate 128 0) 64
    (by simp) (by decide) hsz (by decide)
  refine ⟨s', out', ?_, heq, hlt⟩
  simpa only [Nat.zero_le, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
    show (default : UInt8) = 0 from rfl] using hrun

private theorem encode_blocks_32_spec (out src : Array UInt8) (hsz : src.size < 2 ^ 63) :
    ∃ s' out' : Array UInt8,
      encode_blocks__u8_32 out src = .ok (s', out') ∧
      out' ++ specEncode s' = out ++ specEncode src ∧
      s'.size < 16 := by
  unfold encode_blocks__u8_32
  dsimp only
  have hlen : Hiss.len (Array.replicate 32 (default : UInt8)) = Int64.ofNat 32 := by
    simp [Hiss.len]
  have hdiv : Hiss.div (Hiss.len (Array.replicate 32 (default : UInt8))) 2 = .ok (Int64.ofNat 16) := by
    rw [hlen]; decide
  rw [hdiv]
  dsimp only [bind, Bind.bind, Except.bind]
  have hrc : Hiss.rangeCount 0 (Int64.ofNat 16) = 16 := by decide
  rw [hrc]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  obtain ⟨s', out', hrun, heq, hlt⟩ := encode_blocks_spec_common out src (Array.replicate 32 0) 16
    (by simp) (by decide) hsz (by decide)
  refine ⟨s', out', ?_, heq, hlt⟩
  simpa only [Nat.zero_le, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
    show (default : UInt8) = 0 from rfl] using hrun

/-- Universal specification of `encode` for all inputs (`src.size < 2^63`). -/
theorem encode_eq_spec (out src : Array UInt8) (hsz : src.size < 2 ^ 63) :
    encode out src = .ok (out ++ specEncode src) := by
  unfold encode
  have hlen_s : (Hiss.len src).toInt = src.size := int64_len_eq src hsz
  by_cases h16 : src.size < 16
  · have hc : Hiss.len src < 16 := by
      simp [Int64.lt_iff_toInt_lt, hlen_s]; omega
    rw [if_pos hc]
    simp only [encode_bytes_eq_spec, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
  · have hc : ¬ (Hiss.len src < 16) := by
      simp [Int64.lt_iff_toInt_lt, hlen_s]; omega
    rw [if_neg hc]
    by_cases h64 : 64 ≤ src.size
    · have hc64 : Hiss.len src ≥ 64 := by
        simp [ge_iff_le, Int64.le_iff_toInt_le, hlen_s]; omega
      obtain ⟨s1, o1, hrun1, heq1, hs1_lt⟩ := encode_blocks_128_spec out src hsz
      rw [if_pos hc64, hrun1]
      dsimp only [bind, Bind.bind, Except.bind]
      have hs1_sz : s1.size < 2 ^ 63 := by omega
      have hlen_s1 : (Hiss.len s1).toInt = s1.size := int64_len_eq s1 hs1_sz
      by_cases h16_1 : 16 ≤ s1.size
      · have hc16 : Hiss.len s1 ≥ 16 := by
          simp [ge_iff_le, Int64.le_iff_toInt_le, hlen_s1]; omega
        rw [if_pos hc16]
        obtain ⟨s2, o2, hrun2, heq2, _⟩ := encode_blocks_32_spec o1 s1 hs1_sz
        rw [hrun2]
        dsimp only [bind, Bind.bind, Except.bind]
        simp only [encode_bytes_eq_spec, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
        rw [heq2, heq1]
      · have hc16 : ¬ (Hiss.len s1 ≥ 16) := by
          simp [ge_iff_le, Int64.le_iff_toInt_le, hlen_s1]; omega
        rw [if_neg hc16]
        simp only [encode_bytes_eq_spec, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
        rw [heq1]
    · have hc64 : ¬ (Hiss.len src ≥ 64) := by
        simp [ge_iff_le, Int64.le_iff_toInt_le, hlen_s]; omega
      have hc16 : Hiss.len src ≥ 16 := by
        simp [ge_iff_le, Int64.le_iff_toInt_le, hlen_s]; omega
      rw [if_neg hc64]
      dsimp only
      obtain ⟨s2, o2, hrun2, heq2, _⟩ := encode_blocks_32_spec out src hsz
      rw [if_pos hc16, hrun2]
      dsimp only [bind, Bind.bind, Except.bind]
      simp only [encode_bytes_eq_spec, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
      rw [heq2]

theorem encode_len (out src : Array UInt8) (hsz : src.size < 2 ^ 63) :
    ∃ res, encode out src = .ok res ∧ res.size = out.size + 2 * src.size := by
  refine ⟨out ++ specEncode src, encode_eq_spec out src hsz, ?_⟩
  simp [specEncode_size]

theorem encode_preserves_prefix (out src : Array UInt8) (hsz : src.size < 2 ^ 63) :
    ∃ res, encode out src = .ok res ∧ ∀ i (hi : i < out.size), res[i]! = out[i] := by
  refine ⟨out ++ specEncode src, encode_eq_spec out src hsz, ?_⟩
  intro i hi
  rw [getElem!_pos (out ++ specEncode src) i (by simp; omega),
      Array.getElem_append_left hi]

theorem encode_lowercase_canonical (out src : Array UInt8) (hsz : src.size < 2 ^ 63) :
    ∃ res, encode out src = .ok res ∧
      ∀ i, out.size ≤ i → i < res.size → isLowerHex res[i]! = true := by
  refine ⟨out ++ specEncode src, encode_eq_spec out src hsz, ?_⟩
  intro i hlo hhi
  have hsub : i - out.size < (specEncode src).size := by simp at hhi; omega
  have hmem : (specEncode src)[i - out.size] ∈ specEncodeList src.toList := by
    have := Array.getElem_mem hsub
    simpa [specEncode] using this
  have hval : (out ++ specEncode src)[i]! = (specEncode src)[i - out.size] := by
    rw [getElem!_pos (out ++ specEncode src) i (by simpa using hhi),
        Array.getElem_append_right hlo]
  rw [hval]
  exact specEncodeList_all_lower src.toList _ hmem

/-- Odd-length input leaves `out` unchanged and returns `false`. -/
theorem decode_odd_len_atomic (out src : Array UInt8) (hodd : src.size % 2 = 1)
    (hsz : src.size < 2 ^ 63) :
    decode out src = .ok (false, out) := by
  unfold decode
  have hlen : (Hiss.len src).toInt = src.size := int64_len_eq src hsz
  have hmod : Hiss.emod (Hiss.len src) 2 = .ok 1 := by
    unfold Hiss.emod
    have h2 : GooseInt.toInt (2 : Int64) = 2 := by decide
    have hne : (GooseInt.toInt (2 : Int64) == 0) = false := by decide
    simp only [hne, Bool.false_eq_true, ↓reduceIte, goose_int_toInt_i64, hlen, h2]
    congr 1
    have : Int.emod (src.size : Int) 2 = 1 := by
      change ((src.size : Int) % ((2 : Nat) : Int)) = ((1 : Nat) : Int)
      rw [← Int.natCast_emod, hodd]
    rw [this]; decide
  rw [hmod]
  simp [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]

private theorem specDecodeValidList_append_even (a b : List UInt8) (ha : a.length % 2 = 0) :
    specDecodeValidList (a ++ b) = (specDecodeValidList a && specDecodeValidList b) := by
  induction a using specDecodeValidList.induct with
  | case1 => simp [specDecodeValidList]
  | case2 x => simp at ha
  | case3 x y rest ih =>
      simp only [List.length_cons] at ha
      simp [specDecodeValidList, ih (by omega), Bool.and_assoc]

private theorem specDecodeBytesList_append_even (a b : List UInt8) (ha : a.length % 2 = 0) :
    specDecodeBytesList (a ++ b) = specDecodeBytesList a ++ specDecodeBytesList b := by
  induction a using specDecodeBytesList.induct with
  | case1 => simp [specDecodeBytesList]
  | case2 x => simp at ha
  | case3 x y rest ih =>
      simp only [List.length_cons] at ha
      simp [specDecodeBytesList, ih (by omega)]

private theorem specDecodeValidList_iff (xs : List UInt8) (heven : xs.length % 2 = 0) :
    specDecodeValidList xs = true ↔
      ∀ j, j < xs.length / 2 → value xs[2 * j]! < INVALID ∧ value xs[2 * j + 1]! < INVALID := by
  induction xs using specDecodeValidList.induct with
  | case1 => simp [specDecodeValidList]
  | case2 x => simp at heven
  | case3 x y rest ih =>
      simp only [List.length_cons] at heven ⊢
      rw [specDecodeValidList, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        decide_eq_true_eq, ih (by omega)]
      constructor
      · rintro ⟨⟨hx, hy⟩, hrest⟩ j hj
        cases j with
        | zero => simpa using And.intro hx hy
        | succ j' =>
            have e0 : 2 * (j' + 1) = (2 * j') + 2 := by omega
            have e1 : 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 := by omega
            simpa [e0, e1] using hrest j' (by omega)
      · intro hall
        refine ⟨⟨(hall 0 (by omega)).1, (hall 0 (by omega)).2⟩, ?_⟩
        intro j hj
        have e0 : 2 * (j + 1) = (2 * j) + 2 := by omega
        have e1 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
        simpa [e0, e1] using hall (j + 1) (by omega)

private theorem specDecodeBytesList_get (xs : List UInt8) (j : Nat) (hj : j < xs.length / 2) :
    (specDecodeBytesList xs)[j]! =
      ((Hiss.shl (value xs[2 * j]!) 4) ||| ((value xs[2 * j + 1]!) &&& 15)) := by
  induction xs using specDecodeBytesList.induct generalizing j with
  | case1 => simp at hj
  | case2 x => simp at hj
  | case3 x y rest ih =>
      cases j with
      | zero => simp [specDecodeBytesList]
      | succ j' =>
          have e0 : 2 * (j' + 1) = (2 * j') + 2 := by omega
          have e1 : 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 := by omega
          simp only [specDecodeBytesList, e0, e1, List.getElem!_cons_succ]
          exact ih j' (by simp at hj; omega)

private theorem specDecodeBytesList_length (xs : List UInt8) :
    (specDecodeBytesList xs).length = xs.length / 2 := by
  induction xs using specDecodeBytesList.induct with
  | case1 => rfl
  | case2 x => simp [specDecodeBytesList]
  | case3 x y rest ih => simp [specDecodeBytesList, ih]; omega

private theorem decode_blocks_spec_common (out src init_bytes : Array UInt8) (seen : UInt8) (n : Nat)
    (hnb : init_bytes.size = n) (hnpos : 0 < n) (heven : src.size % 2 = 0)
    (hsz : src.size < 2 ^ 63) (h2n : 2 * n < 2 ^ 63) :
    ∃ (s' : Array UInt8) (all' : UInt8) (out' : Array UInt8),
      (do
        let res ← forIn Lean.Loop.mk (out, src, init_bytes, seen)
          (fun _ (co, cs, cb, call) => do
            if Hiss.len cs ≥ 2 * Int64.ofNat n then
              let step0 : UInt8 := 0
              let (cb', step') ← forIn (m := Res) (List.range' 0 n) (cb, step0)
                (fun idx (b, st) => do
                  let i : Int64 := 0 + Int64.ofNat idx
                  let a := value (← Hiss.get cs (2 * i))
                  let b0 := value (← Hiss.get cs ((2 * i) + 1))
                  let st' := st ||| (a ||| b0)
                  let b' ← Hiss.set b i ((Hiss.shl a 4) ||| (b0 &&& 15))
                  pure (ForInStep.yield (b', st')))
              let ns ← Hiss.slice cs (2 * Int64.ofNat n) (Hiss.len cs)
              pure (ForInStep.yield (co ++ cb', ns, cb', call ||| step'))
            else
              pure (ForInStep.done (co, cs, cb, call)))
        pure (res.2.1, res.2.2.2, res.1)) = .ok (s', all', out') ∧
      out' ++ specDecodeBytes s' = out ++ specDecodeBytes src ∧
      ((all' < INVALID ∧ specDecodeValidList s'.toList = true) ↔
        (seen < INVALID ∧ specDecodeValidList src.toList = true)) ∧
      s'.size % 2 = 0 ∧
      s'.size < 2 * n := by
  let step : Unit → (Array UInt8 × Array UInt8 × Array UInt8 × UInt8) →
      Res (ForInStep (Array UInt8 × Array UInt8 × Array UInt8 × UInt8)) :=
    fun _ (co, cs, cb, call) => do
      if Hiss.len cs ≥ 2 * Int64.ofNat n then
        let step0 : UInt8 := 0
        let (cb', step') ← forIn (m := Res) (List.range' 0 n) (cb, step0)
          (fun idx (b, st) => do
            let i : Int64 := 0 + Int64.ofNat idx
            let a := value (← Hiss.get cs (2 * i))
            let b0 := value (← Hiss.get cs ((2 * i) + 1))
            let st' := st ||| (a ||| b0)
            let b' ← Hiss.set b i ((Hiss.shl a 4) ||| (b0 &&& 15))
            pure (ForInStep.yield (b', st')))
        let ns ← Hiss.slice cs (2 * Int64.ofNat n) (Hiss.len cs)
        pure (ForInStep.yield (co ++ cb', ns, cb', call ||| step'))
      else
        pure (ForInStep.done (co, cs, cb, call))
  let inv : (Array UInt8 × Array UInt8 × Array UInt8 × UInt8) → Prop := fun st =>
    st.1 ++ specDecodeBytes st.2.1 = out ++ specDecodeBytes src ∧
    ((st.2.2.2 < INVALID ∧ specDecodeValidList st.2.1.toList = true) ↔
      (seen < INVALID ∧ specDecodeValidList src.toList = true)) ∧
    st.2.1.size % 2 = 0 ∧
    st.2.1.size ≤ src.size ∧
    st.2.2.1.size = n
  let post : (Array UInt8 × Array UInt8 × Array UInt8 × UInt8) → Prop := fun st =>
    st.1 ++ specDecodeBytes st.2.1 = out ++ specDecodeBytes src ∧
    ((st.2.2.2 < INVALID ∧ specDecodeValidList st.2.1.toList = true) ↔
      (seen < INVALID ∧ specDecodeValidList src.toList = true)) ∧
    st.2.1.size % 2 = 0 ∧
    st.2.1.size < 2 * n
  let var : (Array UInt8 × Array UInt8 × Array UInt8 × UInt8) → Nat := fun st => st.2.1.size
  obtain ⟨res, hloop, hpost⟩ := res_forIn_loop_ind (out, src, init_bytes, seen) step inv post var
    ⟨rfl, Iff.rfl, heven, Nat.le_refl _, hnb⟩ (by
      rintro ⟨co, cs, cb, call⟩ ⟨heq, hv_eq, hcs_ev, hle, hcb⟩
      dsimp only at heq hv_eq hcs_ev hle hcb
      have hcs_lt : cs.size < 2 ^ 63 := Nat.lt_of_le_of_lt hle hsz
      have hlen_cs : (Hiss.len cs).toInt = cs.size := int64_len_eq cs hcs_lt
      have h2n_to : (2 * Int64.ofNat n : Int64).toInt = 2 * n :=
        int64_mul2_toInt h2n
      by_cases hge : 2 * n ≤ cs.size
      · have hcond : Hiss.len cs ≥ 2 * Int64.ofNat n := by
          simp only [ge_iff_le, Int64.le_iff_toInt_le, hlen_cs, h2n_to]; omega
        obtain ⟨cb', step', hfill, hcb'_sz, hcb'_spec, hstep_iff⟩ :=
          decode_block_fill_loop cs cb n hge hcb h2n n (Nat.le_refl _) cb 0 hcb
            (fun _ hj => by omega) (by simp [INVALID])
        simp only [Nat.sub_self] at hfill
        have hslice : Hiss.slice cs (2 * Int64.ofNat n) (Hiss.len cs) = .ok (cs.extract (2 * n) cs.size) := by
          rw [Hiss.slice_of_bounds cs _ _ (by rw [h2n_to]; omega)
            (by rw [h2n_to, hlen_cs]; omega) (by rw [hlen_cs]; omega)]
          simp only [h2n_to, hlen_cs, Int.toNat_natCast, show (2 * (n : Int)).toNat = 2 * n by omega]
        have hsplit : cs = cs.extract 0 (2 * n) ++ cs.extract (2 * n) cs.size :=
          array_split_at cs (2 * n) hge
        have hpref_len : (cs.extract 0 (2 * n)).toList.length = 2 * n := by
          simp only [Array.length_toList, Array.size_extract]; omega
        have hg_pair : ∀ j, j < n →
            (cs.extract 0 (2 * n)).toList[2 * j]! = cs[2 * j]! ∧
            (cs.extract 0 (2 * n)).toList[2 * j + 1]! = cs[2 * j + 1]! := by
          intro j hj
          constructor
          · rw [getElem!_pos (cs.extract 0 (2 * n)).toList (2 * j) (by rw [hpref_len]; omega),
                getElem!_pos cs (2 * j) (by omega)]
            simp [Array.getElem_extract]
          · rw [getElem!_pos (cs.extract 0 (2 * n)).toList (2 * j + 1) (by rw [hpref_len]; omega),
                getElem!_pos cs (2 * j + 1) (by omega)]
            simp [Array.getElem_extract]
        have hcb'_eq : cb' = specDecodeBytes (cs.extract 0 (2 * n)) := by
          apply Array.ext
          · simp [hcb'_sz, specDecodeBytes, specDecodeBytesList_length, hpref_len]; omega
          · intro j hj1 hj2
            have hj : j < n := by omega
            have hl := hcb'_spec j hj
            have hr := specDecodeBytesList_get (cs.extract 0 (2 * n)).toList j (by rw [hpref_len]; omega)
            have ⟨g0, g1⟩ := hg_pair j hj
            have hrhs : (specDecodeBytes (cs.extract 0 (2 * n)))[j] =
                (specDecodeBytesList (cs.extract 0 (2 * n)).toList)[j]! := by
              have hlj : j < (specDecodeBytesList (cs.extract 0 (2 * n)).toList).length := by
                simpa [specDecodeBytes] using hj2
              rw [getElem!_pos (specDecodeBytesList (cs.extract 0 (2 * n)).toList) j hlj]
              simp [specDecodeBytes]
            rw [← getElem!_pos cb' j hj1, hl, hrhs, hr, g0, g1]
        refine ⟨ForInStep.yield (co ++ cb', cs.extract (2 * n) cs.size, cb', call ||| step'),
          ?_, ?_⟩
        · dsimp only [step]
          rw [if_pos hcond, hfill]
          dsimp only [bind, Bind.bind, Except.bind]
          rw [hslice]
          rfl
        · dsimp only [inv, var]
          refine ⟨⟨?_, ?_, by simp only [Array.size_extract]; omega, by simp only [Array.size_extract]; omega, hcb'_sz⟩, by simp only [Array.size_extract]; omega⟩
          · rw [hcb'_eq, Array.append_assoc, ← heq]
            congr 1
            have hsd : specDecodeBytes cs =
                specDecodeBytes (cs.extract 0 (2 * n)) ++ specDecodeBytes (cs.extract (2 * n) cs.size) := by
              have h1 := congrArg specDecodeBytes hsplit
              have h2 : specDecodeBytes (cs.extract 0 (2 * n) ++ cs.extract (2 * n) cs.size) =
                  specDecodeBytes (cs.extract 0 (2 * n)) ++ specDecodeBytes (cs.extract (2 * n) cs.size) := by
                apply Array.toList_inj.mp
                calc (specDecodeBytes (cs.extract 0 (2 * n) ++ cs.extract (2 * n) cs.size)).toList
                  _ = specDecodeBytesList (cs.extract 0 (2 * n) ++ cs.extract (2 * n) cs.size).toList := rfl
                  _ = specDecodeBytesList ((cs.extract 0 (2 * n)).toList ++ (cs.extract (2 * n) cs.size).toList) := by
                        rw [Array.toList_append]
                  _ = specDecodeBytesList (cs.extract 0 (2 * n)).toList ++
                        specDecodeBytesList (cs.extract (2 * n) cs.size).toList :=
                        specDecodeBytesList_append_even _ _ (by rw [hpref_len]; omega)
                  _ = (specDecodeBytes (cs.extract 0 (2 * n)) ++ specDecodeBytes (cs.extract (2 * n) cs.size)).toList := by
                        rw [Array.toList_append]; rfl
              exact h1.trans h2
            rw [hsd]
          · have hpref_v : (step' < INVALID) ↔ specDecodeValidList (cs.extract 0 (2 * n)).toList = true := by
              rw [hstep_iff, specDecodeValidList_iff _ (by rw [hpref_len]; omega), hpref_len]
              simp only [show 2 * n / 2 = n by omega]
              constructor
              · intro h j hj
                have ⟨g0, g1⟩ := hg_pair j hj
                rw [g0, g1]
                exact h j hj
              · intro h j hj
                have ⟨g0, g1⟩ := hg_pair j hj
                have p := h j hj
                rwa [g0, g1] at p
            rw [← hv_eq, show (call ||| step' < INVALID) ↔ call < INVALID ∧ step' < INVALID from
              or_lt_16_iff call step', hpref_v]
            have hsp : specDecodeValidList cs.toList =
                (specDecodeValidList (cs.extract 0 (2 * n)).toList &&
                  specDecodeValidList (cs.extract (2 * n) cs.size).toList) := by
              have hls : cs.toList =
                  (cs.extract 0 (2 * n)).toList ++ (cs.extract (2 * n) cs.size).toList := by
                exact (congrArg Array.toList hsplit).trans (Array.toList_append ..)
              rw [hls]
              exact specDecodeValidList_append_even
                (cs.extract 0 (2 * n)).toList (cs.extract (2 * n) cs.size).toList (by rw [hpref_len]; omega)
            simp [hsp, Bool.and_eq_true, and_assoc]
      · have hcond : ¬ (Hiss.len cs ≥ 2 * Int64.ofNat n) := by
          simp only [ge_iff_le, Int64.le_iff_toInt_le, hlen_cs, h2n_to]; omega
        refine ⟨ForInStep.done (co, cs, cb, call), ?_, ?_⟩
        · dsimp only [step]; rw [if_neg hcond]; rfl
        · dsimp only [post]; exact ⟨heq, hv_eq, hcs_ev, by omega⟩)
  refine ⟨res.2.1, res.2.2.2, res.1, ?_, hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2⟩
  dsimp only [step] at hloop
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at hloop ⊢
  rw [hloop]

private theorem decode_blocks_64_spec (out src : Array UInt8) (seen : UInt8)
    (heven : src.size % 2 = 0) (hsz : src.size < 2 ^ 63) :
    ∃ (s' : Array UInt8) (all' : UInt8) (out' : Array UInt8),
      decode_blocks__u8_64 out src seen = .ok (s', all', out') ∧
      out' ++ specDecodeBytes s' = out ++ specDecodeBytes src ∧
      ((all' < INVALID ∧ specDecodeValidList s'.toList = true) ↔
        (seen < INVALID ∧ specDecodeValidList src.toList = true)) ∧
      s'.size % 2 = 0 ∧
      s'.size < 128 := by
  unfold decode_blocks__u8_64
  dsimp only
  have hlen : Hiss.len (Array.replicate 64 (default : UInt8)) = Int64.ofNat 64 := by
    simp [Hiss.len]
  rw [hlen]
  have hrc : Hiss.rangeCount 0 (Int64.ofNat 64) = 64 := by decide
  rw [hrc]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  obtain ⟨s', all', out', hrun, heq, hv, hev, hlt⟩ :=
    decode_blocks_spec_common out src (Array.replicate 64 0) seen 64
      (by simp) (by decide) heven hsz (by decide)
  refine ⟨s', all', out', ?_, heq, hv, hev, hlt⟩
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at hrun ⊢
  simpa only [show (default : UInt8) = 0 from rfl] using hrun

private theorem decode_blocks_16_spec (out src : Array UInt8) (seen : UInt8)
    (heven : src.size % 2 = 0) (hsz : src.size < 2 ^ 63) :
    ∃ (s' : Array UInt8) (all' : UInt8) (out' : Array UInt8),
      decode_blocks__u8_16 out src seen = .ok (s', all', out') ∧
      out' ++ specDecodeBytes s' = out ++ specDecodeBytes src ∧
      ((all' < INVALID ∧ specDecodeValidList s'.toList = true) ↔
        (seen < INVALID ∧ specDecodeValidList src.toList = true)) ∧
      s'.size % 2 = 0 ∧
      s'.size < 32 := by
  unfold decode_blocks__u8_16
  dsimp only
  have hlen : Hiss.len (Array.replicate 16 (default : UInt8)) = Int64.ofNat 16 := by
    simp [Hiss.len]
  rw [hlen]
  have hrc : Hiss.rangeCount 0 (Int64.ofNat 16) = 16 := by decide
  rw [hrc]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  obtain ⟨s', all', out', hrun, heq, hv, hev, hlt⟩ :=
    decode_blocks_spec_common out src (Array.replicate 16 0) seen 16
      (by simp) (by decide) heven hsz (by decide)
  refine ⟨s', all', out', ?_, heq, hv, hev, hlt⟩
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at hrun ⊢
  simpa only [show (default : UInt8) = 0 from rfl] using hrun

private theorem decode_blocks_8_spec (out src : Array UInt8) (seen : UInt8)
    (heven : src.size % 2 = 0) (hsz : src.size < 2 ^ 63) :
    ∃ (s' : Array UInt8) (all' : UInt8) (out' : Array UInt8),
      decode_blocks__u8_8 out src seen = .ok (s', all', out') ∧
      out' ++ specDecodeBytes s' = out ++ specDecodeBytes src ∧
      ((all' < INVALID ∧ specDecodeValidList s'.toList = true) ↔
        (seen < INVALID ∧ specDecodeValidList src.toList = true)) ∧
      s'.size % 2 = 0 ∧
      s'.size < 16 := by
  unfold decode_blocks__u8_8
  dsimp only
  have hlen : Hiss.len (Array.replicate 8 (default : UInt8)) = Int64.ofNat 8 := by
    simp [Hiss.len]
  rw [hlen]
  have hrc : Hiss.rangeCount 0 (Int64.ofNat 8) = 8 := by decide
  rw [hrc]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  obtain ⟨s', all', out', hrun, heq, hv, hev, hlt⟩ :=
    decode_blocks_spec_common out src (Array.replicate 8 0) seen 8
      (by simp) (by decide) heven hsz (by decide)
  refine ⟨s', all', out', ?_, heq, hv, hev, hlt⟩
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at hrun ⊢
  simpa only [show (default : UInt8) = 0 from rfl] using hrun

private theorem decode_tail_loop_spec (out src : Array UInt8) (seen : UInt8)
    (heven : src.size % 2 = 0) (hsz : src.size < 2 ^ 63) :
    ∃ (s' : Array UInt8) (seen' : UInt8) (out' : Array UInt8),
      forIn Lean.Loop.mk (out, src, seen) (fun _ (co, cs, cseen) => do
        if Hiss.len cs ≥ 2 then
          let a ← Hiss.get cs 0
          let b ← Hiss.get cs 1
          let va := value a
          let vb := value b
          let ns ← Hiss.slice cs 2 (Hiss.len cs)
          pure (ForInStep.yield (co.push ((Hiss.shl va 4) ||| (vb &&& 15)), ns, cseen ||| (va ||| vb)))
        else
          pure (ForInStep.done (co, cs, cseen))) = .ok (out', s', seen') ∧
      out' = out ++ specDecodeBytes src ∧
      (seen' < INVALID ↔ (seen < INVALID ∧ specDecodeValidList src.toList = true)) := by
  let step : Unit → (Array UInt8 × Array UInt8 × UInt8) →
      Res (ForInStep (Array UInt8 × Array UInt8 × UInt8)) :=
    fun _ (co, cs, cseen) => do
      if Hiss.len cs ≥ 2 then
        let a ← Hiss.get cs 0
        let b ← Hiss.get cs 1
        let va := value a
        let vb := value b
        let ns ← Hiss.slice cs 2 (Hiss.len cs)
        pure (ForInStep.yield (co.push ((Hiss.shl va 4) ||| (vb &&& 15)), ns, cseen ||| (va ||| vb)))
      else
        pure (ForInStep.done (co, cs, cseen))
  let inv : (Array UInt8 × Array UInt8 × UInt8) → Prop := fun st =>
    st.1 ++ specDecodeBytes st.2.1 = out ++ specDecodeBytes src ∧
    ((st.2.2 < INVALID ∧ specDecodeValidList st.2.1.toList = true) ↔
      (seen < INVALID ∧ specDecodeValidList src.toList = true)) ∧
    st.2.1.size % 2 = 0 ∧
    st.2.1.size ≤ src.size
  let post : (Array UInt8 × Array UInt8 × UInt8) → Prop := fun st =>
    st.1 = out ++ specDecodeBytes src ∧
    (st.2.2 < INVALID ↔ (seen < INVALID ∧ specDecodeValidList src.toList = true))
  let var : (Array UInt8 × Array UInt8 × UInt8) → Nat := fun st => st.2.1.size
  obtain ⟨res, hloop, hpost⟩ := res_forIn_loop_ind (out, src, seen) step inv post var
    ⟨rfl, Iff.rfl, heven, Nat.le_refl _⟩ (by
      rintro ⟨co, cs, cseen⟩ ⟨heq, hv_eq, hcs_ev, hle⟩
      dsimp only at heq hv_eq hcs_ev hle
      have hcs_lt : cs.size < 2 ^ 63 := Nat.lt_of_le_of_lt hle hsz
      have hlen_cs : (Hiss.len cs).toInt = cs.size := int64_len_eq cs hcs_lt
      by_cases hge : 2 ≤ cs.size
      · have hcond : Hiss.len cs ≥ 2 := by
          simp only [ge_iff_le, Int64.le_iff_toInt_le, hlen_cs,
            show (2 : Int64).toInt = 2 by decide]
          omega
        have hg0 : Hiss.get cs 0 = .ok cs[0] := by
          rw [Hiss.get_of_bounds cs 0 (by decide)
            (by rw [show (0 : Int64).toInt = 0 by decide]; omega)]
          simp
        have hg1 : Hiss.get cs 1 = .ok cs[1] := by
          rw [Hiss.get_of_bounds cs 1 (by decide)
            (by rw [show (1 : Int64).toInt = 1 by decide]; omega)]
          simp
        have hslice : Hiss.slice cs 2 (Hiss.len cs) = .ok (cs.extract 2 cs.size) := by
          rw [Hiss.slice_of_bounds cs 2 (Hiss.len cs) (by decide)
            (by rw [show (2 : Int64).toInt = 2 by decide, hlen_cs]; omega)
            (by rw [hlen_cs]; omega)]
          simp [hlen_cs]
        have hcons : cs.toList = cs[0] :: cs[1] :: (cs.extract 2 cs.size).toList := by
          have hsplit : cs = cs.extract 0 2 ++ cs.extract 2 cs.size :=
            array_split_at cs 2 hge
          have hpref : (cs.extract 0 2).toList = [cs[0], cs[1]] := by
            apply List.ext_getElem
            · simp [hge]
            · intro i hi1 hi2
              match i with
              | 0 => simp [Array.getElem_extract]
              | 1 => simp [Array.getElem_extract]
          calc cs.toList
            _ = (cs.extract 0 2 ++ cs.extract 2 cs.size).toList := congrArg Array.toList hsplit
            _ = (cs.extract 0 2).toList ++ (cs.extract 2 cs.size).toList := Array.toList_append ..
            _ = cs[0] :: cs[1] :: (cs.extract 2 cs.size).toList := by rw [hpref]; rfl
        refine ⟨ForInStep.yield (co.push ((Hiss.shl (value cs[0]) 4) ||| (value cs[1] &&& 15)),
          cs.extract 2 cs.size, cseen ||| (value cs[0] ||| value cs[1])), ?_, ?_⟩
        · dsimp only [step]
          rw [if_pos hcond, hg0]
          dsimp only [bind, Bind.bind, Except.bind]
          rw [hg1]
          dsimp only [bind, Bind.bind, Except.bind]
          rw [hslice]
          rfl
        · dsimp only [inv, var]
          refine ⟨⟨?_, ?_, by simp only [Array.size_extract]; omega, by simp only [Array.size_extract]; omega⟩, by simp only [Array.size_extract]; omega⟩
          · rw [← heq]
            apply Array.ext_iff.mpr
            rw [specDecodeBytes, specDecodeBytes, hcons, specDecodeBytesList]
            simp [List.append_assoc]
          · rw [← hv_eq, hcons, specDecodeValidList]
            simp only [INVALID, or_lt_16_iff, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨fun ⟨⟨hc, ha, hb⟩, hr⟩ => ⟨hc, ⟨⟨decide_eq_true ha, decide_eq_true hb⟩, hr⟩⟩,
              fun ⟨hc, ⟨⟨ha, hb⟩, hr⟩⟩ => ⟨⟨hc, of_decide_eq_true ha, of_decide_eq_true hb⟩, hr⟩⟩
      · have hcond : ¬ (Hiss.len cs ≥ 2) := by
          simp only [ge_iff_le, Int64.le_iff_toInt_le, hlen_cs,
            show (2 : Int64).toInt = 2 by decide]
          omega
        have hzero : cs.size = 0 := by omega
        have hnil : cs = #[] := Array.eq_empty_of_size_eq_zero hzero
        subst hnil
        refine ⟨ForInStep.done (co, #[], cseen), ?_, ?_⟩
        · dsimp only [step]; rw [if_neg hcond]; rfl
        · dsimp only [post]
          exact ⟨by simpa [specDecodeBytes, specDecodeBytesList] using heq,
            by simpa [specDecodeValidList] using hv_eq⟩)
  exact ⟨res.2.1, res.2.2, res.1, hloop, hpost.1, hpost.2⟩

private theorem decode_finish_spec (out : Array UInt8) (start : Int64)
    (hstart : start = Hiss.len out) (hsz : out.size < 2 ^ 63)
    (decoded : Array UInt8) (seen : UInt8) (src : Array UInt8)
    (hdec : decoded = out ++ specDecodeBytes src)
    (hv : seen < INVALID ↔ specDecodeValid src = true) :
    (do
      let valid : Bool := seen < INVALID
      let mut out' := decoded
      if !valid then
        out' ← Hiss.resizeShrink out' start
      pure (valid, out')) = .ok (
        if specDecodeValid src then (true, out ++ specDecodeBytes src)
        else (false, out)) := by
  have hst_to : start.toInt = out.size := by rw [hstart]; exact int64_len_eq out hsz
  by_cases hval : specDecodeValid src = true
  · have hlt : decide (seen < INVALID) = true := decide_eq_true (hv.mpr hval)
    simp [hval, hlt, hdec, pure, Pure.pure, Except.pure]
  · have hfalse : specDecodeValid src = false := by cases h : specDecodeValid src <;> simp_all
    have hlt : decide (seen < INVALID) = false := decide_eq_false (fun h => hval (hv.mp h))
    have hshrink : Hiss.resizeShrink decoded start = .ok out := by
      subst hdec
      unfold Hiss.resizeShrink
      have h0 : 0 ≤ start.toInt := by omega
      have hle : start.toInt.toNat ≤ (out ++ specDecodeBytes src).size := by
        rw [hst_to, Int.toNat_natCast]; simp
      simp [h0, hle, hst_to, Array.extract_append_left]
    simp [hfalse, hlt, hshrink, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]

/-- Universal specification of `decode` on even-length inputs (`out.size + src.size < 2^63`). -/
theorem decode_eq_spec (out src : Array UInt8) (heven : src.size % 2 = 0)
    (hsz : out.size + src.size < 2 ^ 63) :
    decode out src = .ok (
      if specDecodeValid src then (true, out ++ specDecodeBytes src)
      else (false, out)) := by
  unfold decode
  have hlen_s : (Hiss.len src).toInt = src.size := int64_len_eq src (by omega)
  have hmod : Hiss.emod (Hiss.len src) 2 = .ok 0 := by
    unfold Hiss.emod
    have h2 : GooseInt.toInt (2 : Int64) = 2 := by decide
    have hne : (GooseInt.toInt (2 : Int64) == 0) = false := by decide
    simp only [hne, Bool.false_eq_true, ↓reduceIte, goose_int_toInt_i64, hlen_s, h2]
    congr 1
    have : Int.emod (src.size : Int) 2 = 0 := by
      change ((src.size : Int) % ((2 : Nat) : Int)) = ((0 : Nat) : Int)
      rw [← Int.natCast_emod, heven]
    rw [this]; decide
  rw [hmod]
  dsimp only [bind, Bind.bind, Except.bind]
  have hval_iff : ∀ seen : UInt8,
      (seen < INVALID ↔ (0 < INVALID ∧ specDecodeValidList src.toList = true)) →
      (seen < INVALID ↔ specDecodeValid src = true) := by
    intro seen h
    have h0 : (0 : UInt8) < INVALID := by decide
    simp only [specDecodeValid, heven, decide_true, Bool.true_and]
    simpa [h0] using h
  have hfinish : ∀ (decoded : Array UInt8) (seen : UInt8),
      decoded = out ++ specDecodeBytes src →
      (seen < INVALID ↔ (0 < INVALID ∧ specDecodeValidList src.toList = true)) →
      (do
        let valid : Bool := seen < INVALID
        let mut out' := decoded
        if !valid then
          out' ← Hiss.resizeShrink out' (Hiss.len out)
        pure (valid, out')) = .ok (
          if specDecodeValid src then (true, out ++ specDecodeBytes src)
          else (false, out)) :=
    fun d sn hd hv => decode_finish_spec out (Hiss.len out) rfl (by omega) d sn src hd (hval_iff sn hv)
  by_cases h128 : 128 ≤ src.size
  · have hc128 : Hiss.len src ≥ 128 := by
      simp [ge_iff_le, Int64.le_iff_toInt_le, hlen_s]; omega
    obtain ⟨s1, seen1, out1, hb64, heq1, hv1, hs1_ev, hs1_lt⟩ :=
      decode_blocks_64_spec out src 0 heven (by omega)
    have hsz1 : out1.size + s1.size < 2 ^ 63 := by
      have hlen1 : out1.size + s1.size / 2 = out.size + src.size / 2 := by
        have := congrArg Array.size heq1
        simpa [specDecodeBytes, specDecodeBytesList_length] using this
      omega
    have hlen_s1 : (Hiss.len s1).toInt = s1.size := int64_len_eq s1 (by omega)
    by_cases h32 : 32 ≤ s1.size
    · have hc32 : Hiss.len s1 ≥ 32 := by
        simp [ge_iff_le, Int64.le_iff_toInt_le, hlen_s1]; omega
      obtain ⟨s2, seen2, out2, hb16, heq2, hv2, hs2_ev, hs2_lt⟩ :=
        decode_blocks_16_spec out1 s1 seen1 hs1_ev (by omega)
      have hsz2 : out2.size + s2.size < 2 ^ 63 := by
        have hlen2 : out2.size + s2.size / 2 = out1.size + s1.size / 2 := by
          have := congrArg Array.size heq2
          simpa [specDecodeBytes, specDecodeBytesList_length] using this
        omega
      rw [if_pos hc128, hb64]; dsimp only [bind, Bind.bind, Except.bind]
      rw [if_pos hc32, hb16]; dsimp only [bind, Bind.bind, Except.bind]
      by_cases h16 : 16 ≤ s2.size
      · have hc16 : Hiss.len s2 ≥ 16 := by
          have := int64_len_eq s2 (by omega)
          simp [ge_iff_le, Int64.le_iff_toInt_le, this]; omega
        obtain ⟨s3, seen3', out3', hb8, heq3', hv3', hs3_ev, _⟩ :=
          decode_blocks_8_spec out2 s2 seen2 hs2_ev (by omega)
        obtain ⟨_, seen4, out4, htl, heq4, hv4⟩ :=
          decode_tail_loop_spec out3' s3 seen3' hs3_ev (by omega)
        rw [if_pos hc16, hb8]
        dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at htl ⊢
        rw [htl]
        exact hfinish out4 seen4 (by rw [heq4, heq3', heq2, heq1]) (by rw [hv4, hv3', hv2, hv1])
      · have hc16 : ¬ (Hiss.len s2 ≥ 16) := by
          have := int64_len_eq s2 (by omega)
          simp [ge_iff_le, Int64.le_iff_toInt_le, this]; omega
        obtain ⟨_, seen4, out4, htl, heq4, hv4⟩ :=
          decode_tail_loop_spec out2 s2 seen2 hs2_ev (by omega)
        rw [if_neg hc16]
        dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at htl ⊢
        rw [htl]
        exact hfinish out4 seen4 (by rw [heq4, heq2, heq1]) (by rw [hv4, hv2, hv1])
    · have hc32 : ¬ (Hiss.len s1 ≥ 32) := by
        simp [ge_iff_le, Int64.le_iff_toInt_le, hlen_s1]; omega
      rw [if_pos hc128, hb64]; dsimp only [bind, Bind.bind, Except.bind]
      rw [if_neg hc32]
      by_cases h16 : 16 ≤ s1.size
      · have hc16 : Hiss.len s1 ≥ 16 := by simp [ge_iff_le, Int64.le_iff_toInt_le, hlen_s1]; omega
        obtain ⟨s3, seen3', out3', hb8, heq3', hv3', hs3_ev, _⟩ :=
          decode_blocks_8_spec out1 s1 seen1 hs1_ev (by omega)
        obtain ⟨_, seen4, out4, htl, heq4, hv4⟩ :=
          decode_tail_loop_spec out3' s3 seen3' hs3_ev (by omega)
        rw [if_pos hc16, hb8]
        dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at htl ⊢
        rw [htl]
        exact hfinish out4 seen4 (by rw [heq4, heq3', heq1]) (by rw [hv4, hv3', hv1])
      · have hc16 : ¬ (Hiss.len s1 ≥ 16) := by simp [ge_iff_le, Int64.le_iff_toInt_le, hlen_s1]; omega
        obtain ⟨_, seen4, out4, htl, heq4, hv4⟩ :=
          decode_tail_loop_spec out1 s1 seen1 hs1_ev (by omega)
        rw [if_neg hc16]
        dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at htl ⊢
        rw [htl]
        exact hfinish out4 seen4 (by rw [heq4, heq1]) (by rw [hv4, hv1])
  · have hc128 : ¬ (Hiss.len src ≥ 128) := by
      simp [ge_iff_le, Int64.le_iff_toInt_le, hlen_s]; omega
    by_cases h32 : 32 ≤ src.size
    · have hc32 : Hiss.len src ≥ 32 := by
        simp [ge_iff_le, Int64.le_iff_toInt_le, hlen_s]; omega
      obtain ⟨s2, seen2, out2, hb16, heq2, hv2, hs2_ev, hs2_lt⟩ :=
        decode_blocks_16_spec out src 0 heven (by omega)
      have hsz2 : out2.size + s2.size < 2 ^ 63 := by
        have hlen2 : out2.size + s2.size / 2 = out.size + src.size / 2 := by
          have := congrArg Array.size heq2
          simpa [specDecodeBytes, specDecodeBytesList_length] using this
        omega
      rw [if_neg hc128, if_pos hc32, hb16]; dsimp only [bind, Bind.bind, Except.bind]
      by_cases h16 : 16 ≤ s2.size
      · have hc16 : Hiss.len s2 ≥ 16 := by
          have := int64_len_eq s2 (by omega)
          simp [ge_iff_le, Int64.le_iff_toInt_le, this]; omega
        obtain ⟨s3, seen3', out3', hb8, heq3', hv3', hs3_ev, _⟩ :=
          decode_blocks_8_spec out2 s2 seen2 hs2_ev (by omega)
        obtain ⟨_, seen4, out4, htl, heq4, hv4⟩ :=
          decode_tail_loop_spec out3' s3 seen3' hs3_ev (by omega)
        rw [if_pos hc16, hb8]
        dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at htl ⊢
        rw [htl]
        exact hfinish out4 seen4 (by rw [heq4, heq3', heq2]) (by rw [hv4, hv3', hv2])
      · have hc16 : ¬ (Hiss.len s2 ≥ 16) := by
          have := int64_len_eq s2 (by omega)
          simp [ge_iff_le, Int64.le_iff_toInt_le, this]; omega
        obtain ⟨_, seen4, out4, htl, heq4, hv4⟩ :=
          decode_tail_loop_spec out2 s2 seen2 hs2_ev (by omega)
        rw [if_neg hc16]
        dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at htl ⊢
        rw [htl]
        exact hfinish out4 seen4 (by rw [heq4, heq2]) (by rw [hv4, hv2])
    · have hc32 : ¬ (Hiss.len src ≥ 32) := by
        simp [ge_iff_le, Int64.le_iff_toInt_le, hlen_s]; omega
      rw [if_neg hc128, if_neg hc32]
      by_cases h16 : 16 ≤ src.size
      · have hc16 : Hiss.len src ≥ 16 := by simp [ge_iff_le, Int64.le_iff_toInt_le, hlen_s]; omega
        obtain ⟨s3, seen3', out3', hb8, heq3', hv3', hs3_ev, _⟩ :=
          decode_blocks_8_spec out src 0 heven (by omega)
        obtain ⟨_, seen4, out4, htl, heq4, hv4⟩ :=
          decode_tail_loop_spec out3' s3 seen3' hs3_ev (by omega)
        rw [if_pos hc16, hb8]
        dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at htl ⊢
        rw [htl]
        exact hfinish out4 seen4 (by rw [heq4, heq3']) (by rw [hv4, hv3'])
      · have hc16 : ¬ (Hiss.len src ≥ 16) := by simp [ge_iff_le, Int64.le_iff_toInt_le, hlen_s]; omega
        obtain ⟨_, seen4, out4, htl, heq4, hv4⟩ :=
          decode_tail_loop_spec out src 0 heven (by omega)
        rw [if_neg hc16]
        dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at htl ⊢
        rw [htl]
        exact hfinish out4 seen4 heq4 hv4

/-- Invalid input (odd length or any non-hex byte) leaves `out` unchanged and returns `false`. -/
theorem decode_invalid_atomic (out src : Array UInt8) (hinv : specDecodeValid src = false)
    (hsz : out.size + src.size < 2 ^ 63) :
    decode out src = .ok (false, out) := by
  by_cases hev : src.size % 2 = 0
  · rw [decode_eq_spec out src hev hsz, hinv]
    simp
  · exact decode_odd_len_atomic out src (by omega) (by omega)

/-- Full round-trip: decoding the output of `encode #[] src` recovers `src` appended to `out`. -/
theorem decode_encode_roundtrip (out src : Array UInt8)
    (hsz : out.size + 2 * src.size < 2 ^ 63) :
    ∃ enc, encode #[] src = .ok enc ∧ decode out enc = .ok (true, out ++ src) := by
  refine ⟨specEncode src, by simpa using encode_eq_spec #[] src (by omega), ?_⟩
  have hev : (specEncode src).size % 2 = 0 := by simp [specEncode_size]
  rw [decode_eq_spec out (specEncode src) hev (by rw [specEncode_size]; exact hsz),
    specDecodeValid_encode, specDecodeBytes_encode]
  simp

private theorem pack_nibble_hi (a b : UInt8) (ha : a < 16) (hb : b < 16) :
    Hiss.shr ((Hiss.shl a 4) ||| (b &&& 15)) 4 = a := by
  simp only [shr_u8_nat_eq, shl_u8_nat_eq, show UInt8.ofNat (4 % 8) = 4 from rfl]
  bv_decide

private theorem pack_nibble_lo (a b : UInt8) (ha : a < 16) (hb : b < 16) :
    (((Hiss.shl a 4) ||| (b &&& 15)) &&& 15) = b := by
  simp only [shl_u8_nat_eq, show UInt8.ofNat (4 % 8) = 4 from rfl]
  bv_decide

private theorem specEncodeList_decode_canonical (xs : List UInt8)
    (heven : xs.length % 2 = 0) (hv : specDecodeValidList xs = true) :
    specEncodeList (specDecodeBytesList xs) = xs.map asciiLowerHex := by
  induction xs using specDecodeValidList.induct with
  | case1 => rfl
  | case2 x => simp at heven
  | case3 x y rest ih =>
      simp only [List.length_cons] at heven
      simp only [specDecodeValidList, Bool.and_eq_true, decide_eq_true_eq] at hv
      have ⟨⟨hx, hy⟩, hrest⟩ := hv
      have hdx : isHexDigit x = true := by
        cases h : isHexDigit x
        · have := (value_invalid_iff x).mpr h
          rw [this] at hx; simp [INVALID] at hx
        · rfl
      have hdy : isHexDigit y = true := by
        cases h : isHexDigit y
        · have := (value_invalid_iff y).mpr h
          rw [this] at hy; simp [INVALID] at hy
        · rfl
      simp only [INVALID] at hx hy
      rw [specDecodeBytesList, specEncodeList,
        pack_nibble_hi (value x) (value y) hx hy,
        pack_nibble_lo (value x) (value y) hx hy,
        digit_value_canonical x hdx, digit_value_canonical y hdy,
        ih (by omega) hrest]
      rfl

/-- Canonicalization: re-encoding any valid hex input yields its lowercase equivalent. -/
theorem encode_decode_canonical (src : Array UInt8) (hsz : src.size < 2 ^ 63)
    (hv : specDecodeValid src = true) :
    ∃ dec, decode #[] src = .ok (true, dec) ∧ encode #[] dec = .ok (src.map asciiLowerHex) := by
  simp only [specDecodeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  obtain ⟨heven, hvl⟩ := hv
  refine ⟨specDecodeBytes src, ?_, ?_⟩
  · rw [decode_eq_spec #[] src heven (by simpa using hsz)]
    simp [specDecodeValid, heven, hvl]
  · have hdsz : (specDecodeBytes src).size < 2 ^ 63 := by
      simp [specDecodeBytes, specDecodeBytesList_length]; omega
    have henc := encode_eq_spec #[] (specDecodeBytes src) hdsz
    have htl : (specDecodeBytes src).toList = specDecodeBytesList src.toList := rfl
    rw [Array.empty_append, specEncode, htl,
      specEncodeList_decode_canonical src.toList (by simpa using heven) hvl] at henc
    rw [henc]
    congr 1
    apply Array.ext_iff.mpr
    simp [Array.toList_map]

end HissTests.HexProps
