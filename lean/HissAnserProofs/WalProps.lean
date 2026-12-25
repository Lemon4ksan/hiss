-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Formal proofs over `HissAnserProofs.Gen.Wal` (translated from anser/storage/wal.goose).
import Std.Tactic.BVDecide
import HissAnserProofs.Gen.Wal

namespace HissAnserProofs.WalProps

open Hiss
open HissAnserProofs.Gen.Wal

-- Standard IEEE 802.3 CRC32 test vectors:
#guard wal_crc32 #[49, 50, 51, 52, 53, 54, 55, 56, 57] == 0xCBF43926 -- "123456789"
#guard wal_crc32 #[97] == 0xE8B7BE43 -- "a"
#guard wal_crc32 #[] == 0
#guard wal_crc32 #[84, 104, 101, 32, 113, 117, 105, 99, 107, 32, 98, 114, 111, 119, 110, 32, 102, 111, 120, 32, 106, 117, 109, 112, 115, 32, 111, 118, 101, 114, 32, 116, 104, 101, 32, 108, 97, 122, 121, 32, 100, 111, 103] == 0x414FA339
#guard wal_put_u32_le #[] 0x04030201 == #[0x01, 0x02, 0x03, 0x04]
#guard decode_u32_le (wal_put_u32_le #[] 0xDEADBEEF) 0 == .ok (0xDEADBEEF, true, 4)
#guard decode_i64_le (wal_put_i64_le #[] (-123456789012345)) 0 == .ok (-123456789012345, true, 8)
#guard decode_u32_le #[1, 2, 3] 0 == .ok (0, false, 0)
#guard decode_u32_le #[1, 2, 3, 4] (-1) == .ok (0, false, -1)
-- Int64 wraparound bug in `decode_u32_le`: `pos + 4` wraps negative even on an empty buffer.
#guard decode_u32_le #[] (Int64.ofNat (2 ^ 63 - 2)) == .error .outOfBounds

theorem decode_u32_le_short (src : Array UInt8) (pos : Int64)
    (h : pos.toInt < 0 ∨ (pos + 4).toInt > src.size) (hsz : src.size < 2 ^ 63) :
    decode_u32_le src pos = .ok (0, false, pos) := by
  unfold decode_u32_le Hiss.len
  have hcond : ¬ (pos >= 0 && pos + 4 <= Int64.ofNat src.size) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    intro ⟨h0, h1⟩
    rw [Int64.le_iff_toInt_le, int64_toInt_ofNat_lt hsz] at h1
    have h0' : (0 : Int) ≤ pos.toInt := by
      have : (0 : Int64).toInt ≤ pos.toInt := Int64.le_iff_toInt_le.mp h0
      have hz : (0 : Int64).toInt = 0 := by decide
      omega
    omega
  simp [hcond, pure, Except.pure]

private theorem decode_u32_le_4 (b0 b1 b2 b3 : UInt8) :
    decode_u32_le #[b0, b1, b2, b3] 0 =
      .ok ((((Hiss.cast b0 : UInt32) ||| (Hiss.shl (Hiss.cast b1 : UInt32) 8)) |||
            (Hiss.shl (Hiss.cast b2 : UInt32) 16)) |||
            (Hiss.shl (Hiss.cast b3 : UInt32) 24), true, 4) := by
  unfold decode_u32_le
  dsimp only
  simp only [Hiss.len, List.size_toArray, List.length_cons, List.length_nil]
  rw [show (decide ((0 : Int64) ≥ 0) && decide ((0 : Int64) + 4 ≤ Int64.ofNat 4)) = true from by decide]
  rw [Bool.not_true, ite_eq_right Bool.false_ne_true]
  rw [Hiss.get_of_bounds #[b0, b1, b2, b3] 0 (by decide) (by simp)]
  rw [Hiss.get_of_bounds #[b0, b1, b2, b3] (0 + 1) (by decide) (by simp)]
  rw [Hiss.get_of_bounds #[b0, b1, b2, b3] (0 + 2) (by decide) (by simp)]
  rw [Hiss.get_of_bounds #[b0, b1, b2, b3] (0 + 3) (by decide) (by simp)]
  rfl

private theorem decode_u32_le_8_0 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    decode_u32_le #[b0, b1, b2, b3, b4, b5, b6, b7] 0 =
      .ok ((((Hiss.cast b0 : UInt32) ||| (Hiss.shl (Hiss.cast b1 : UInt32) 8)) |||
            (Hiss.shl (Hiss.cast b2 : UInt32) 16)) |||
            (Hiss.shl (Hiss.cast b3 : UInt32) 24), true, 4) := by
  unfold decode_u32_le
  dsimp only
  simp only [Hiss.len, List.size_toArray, List.length_cons, List.length_nil]
  rw [show (decide ((0 : Int64) ≥ 0) && decide ((0 : Int64) + 4 ≤ Int64.ofNat 8)) = true from by decide]
  rw [Bool.not_true, ite_eq_right Bool.false_ne_true]
  rw [Hiss.get_of_bounds #[b0, b1, b2, b3, b4, b5, b6, b7] 0 (by decide) (by simp)]
  rw [Hiss.get_of_bounds #[b0, b1, b2, b3, b4, b5, b6, b7] (0 + 1) (by decide) (by simp)]
  rw [Hiss.get_of_bounds #[b0, b1, b2, b3, b4, b5, b6, b7] (0 + 2) (by decide) (by simp)]
  rw [Hiss.get_of_bounds #[b0, b1, b2, b3, b4, b5, b6, b7] (0 + 3) (by decide) (by simp)]
  rfl

private theorem decode_u32_le_8_4 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    decode_u32_le #[b0, b1, b2, b3, b4, b5, b6, b7] 4 =
      .ok ((((Hiss.cast b4 : UInt32) ||| (Hiss.shl (Hiss.cast b5 : UInt32) 8)) |||
            (Hiss.shl (Hiss.cast b6 : UInt32) 16)) |||
            (Hiss.shl (Hiss.cast b7 : UInt32) 24), true, 8) := by
  unfold decode_u32_le
  dsimp only
  simp only [Hiss.len, List.size_toArray, List.length_cons, List.length_nil]
  rw [show (decide ((4 : Int64) ≥ 0) && decide ((4 : Int64) + 4 ≤ Int64.ofNat 8)) = true from by decide]
  rw [Bool.not_true, ite_eq_right Bool.false_ne_true]
  rw [Hiss.get_of_bounds #[b0, b1, b2, b3, b4, b5, b6, b7] 4 (by decide) (by simp)]
  rw [Hiss.get_of_bounds #[b0, b1, b2, b3, b4, b5, b6, b7] (4 + 1) (by decide) (by simp)]
  rw [Hiss.get_of_bounds #[b0, b1, b2, b3, b4, b5, b6, b7] (4 + 2) (by decide) (by simp)]
  rw [Hiss.get_of_bounds #[b0, b1, b2, b3, b4, b5, b6, b7] (4 + 3) (by decide) (by simp)]
  rfl

private theorem u32_le_reassemble (v : UInt32) :
    ((((Hiss.cast (Hiss.cast (v &&& 0xFF) : UInt8) : UInt32) |||
       (Hiss.shl (Hiss.cast (Hiss.cast ((Hiss.shr v 8) &&& 0xFF) : UInt8) : UInt32) 8)) |||
       (Hiss.shl (Hiss.cast (Hiss.cast ((Hiss.shr v 16) &&& 0xFF) : UInt8) : UInt32) 16)) |||
       (Hiss.shl (Hiss.cast (Hiss.cast ((Hiss.shr v 24) &&& 0xFF) : UInt8) : UInt32) 24)) = v := by
  have hc8 : UInt32.ofNat (8 % 32) = 8 := rfl
  have hc16 : UInt32.ofNat (16 % 32) = 16 := rfl
  have hc24 : UInt32.ofNat (24 % 32) = 24 := rfl
  apply UInt32.eq_of_toBitVec_eq
  simp only [cast_u32_u8_eq, cast_u8_u32_eq, shr_u32_nat_eq, shl_u32_nat_eq, hc8, hc16, hc24]
  bv_decide

theorem decode_u32_le_put_u32_le (v : UInt32) :
    decode_u32_le (wal_put_u32_le #[] v) 0 = .ok (v, true, 4) := by
  have happ : wal_put_u32_le #[] v =
      #[(Hiss.cast (v &&& 0xFF) : UInt8),
        (Hiss.cast ((Hiss.shr v 8) &&& 0xFF) : UInt8),
        (Hiss.cast ((Hiss.shr v 16) &&& 0xFF) : UInt8),
        (Hiss.cast ((Hiss.shr v 24) &&& 0xFF) : UInt8)] := rfl
  rw [happ, decode_u32_le_4, u32_le_reassemble]

theorem decode_i64_le_put_i64_le (v : Int64) :
    decode_i64_le (wal_put_i64_le #[] v) 0 = .ok (v, true, 8) := by
  have hc32 : UInt64.ofNat (32 % 64) = 32 := rfl
  let u : UInt64 := Hiss.cast v
  let lo : UInt32 := Hiss.cast (u &&& 0xFFFFFFFF)
  let hi : UInt32 := Hiss.cast ((Hiss.shr u 32) &&& 0xFFFFFFFF)
  have happ : wal_put_i64_le #[] v =
      #[(Hiss.cast (lo &&& 0xFF) : UInt8),
        (Hiss.cast ((Hiss.shr lo 8) &&& 0xFF) : UInt8),
        (Hiss.cast ((Hiss.shr lo 16) &&& 0xFF) : UInt8),
        (Hiss.cast ((Hiss.shr lo 24) &&& 0xFF) : UInt8),
        (Hiss.cast (hi &&& 0xFF) : UInt8),
        (Hiss.cast ((Hiss.shr hi 8) &&& 0xFF) : UInt8),
        (Hiss.cast ((Hiss.shr hi 16) &&& 0xFF) : UInt8),
        (Hiss.cast ((Hiss.shr hi 24) &&& 0xFF) : UInt8)] := rfl
  rw [happ]
  unfold decode_i64_le
  dsimp only
  rw [decode_u32_le_8_0]
  dsimp only [bind, Except.bind]
  rw [decode_u32_le_8_4]
  dsimp only [bind, Except.bind, pure, Except.pure]
  rw [u32_le_reassemble lo, u32_le_reassemble hi]
  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  congr 1; congr 1
  rw [← Int64.toBitVec_inj]
  simp only [u, lo, hi, cast_i64_u64_eq, cast_u64_i64_eq, cast_u64_u32_eq,
    cast_u32_u64_eq, shr_u64_nat_eq, shl_u64_nat_eq, hc32]
  bv_decide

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

-- General arbitrary-position decode and arbitrary-prefix round-trips for `u32` and `i64`.
theorem decode_u32_le_at (src : Array UInt8) (pos : Int64)
    (hlo : 0 ≤ pos.toInt) (hhi : pos.toInt + 4 ≤ src.size) (hsz : src.size < 2 ^ 63) :
    let p := pos.toInt.toNat
    decode_u32_le src pos =
      .ok ((((Hiss.cast (src[p]'(by omega)) : UInt32) |||
             (Hiss.shl (Hiss.cast (src[p + 1]'(by omega)) : UInt32) 8)) |||
             (Hiss.shl (Hiss.cast (src[p + 2]'(by omega)) : UInt32) 16)) |||
             (Hiss.shl (Hiss.cast (src[p + 3]'(by omega)) : UInt32) 24), true, pos + 4) := by
  dsimp only
  have hlen : (Hiss.len src).toInt = (src.size : Int) := int64_toInt_ofNat_lt hsz
  have ha1 : (pos + 1).toInt = pos.toInt + 1 := by
    simpa using int64_add_ofNat_toInt pos 1 hlo (by omega)
  have ha2 : (pos + 2).toInt = pos.toInt + 2 := by
    simpa using int64_add_ofNat_toInt pos 2 hlo (by omega)
  have ha3 : (pos + 3).toInt = pos.toInt + 3 := by
    simpa using int64_add_ofNat_toInt pos 3 hlo (by omega)
  have ha4 : (pos + 4).toInt = pos.toInt + 4 := by
    simpa using int64_add_ofNat_toInt pos 4 hlo (by omega)
  have hge0 : pos >= 0 := by
    change (0 : Int64) ≤ pos
    exact Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
  have hle4 : pos + 4 ≤ Hiss.len src := Int64.le_iff_toInt_le.mpr (by omega)
  unfold decode_u32_le
  simp only [hge0, hle4, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Hiss.get_of_bounds src pos hlo (by omega)]
  rw [Hiss.get_of_bounds src (pos + 1) (by omega) (by omega)]
  rw [Hiss.get_of_bounds src (pos + 2) (by omega) (by omega)]
  rw [Hiss.get_of_bounds src (pos + 3) (by omega) (by omega)]
  have hi1 : (pos + 1).toInt.toNat = pos.toInt.toNat + 1 := by omega
  have hi2 : (pos + 2).toInt.toNat = pos.toInt.toNat + 2 := by omega
  have hi3 : (pos + 3).toInt.toNat = pos.toInt.toNat + 3 := by omega
  simp only [hi1, hi2, hi3, bind, Except.bind, pure, Except.pure]

theorem wal_put_u32_le_size (out : Array UInt8) (v : UInt32) :
    (wal_put_u32_le out v).size = out.size + 4 := by
  simp [wal_put_u32_le, Id.run, pure, Pure.pure]

theorem wal_put_u32_le_prefix_eq (out : Array UInt8) (v : UInt32) (i : Nat) (hi : i < out.size) :
    (wal_put_u32_le out v)[i]'(by rw [wal_put_u32_le_size]; omega) = out[i] := by
  simp only [wal_put_u32_le, Id.run, pure, Pure.pure]
  rw [Array.getElem_push_lt (by simp; omega),
      Array.getElem_push_lt (by simp; omega),
      Array.getElem_push_lt (by simp; omega),
      Array.getElem_push_lt hi]

private theorem get_push_at (xs : Array UInt8) (x : UInt8) (i : Nat) (hi : i = xs.size) :
    (xs.push x)[i]'(by simp [hi]) = x := by
  subst hi
  exact Array.getElem_push_eq

private theorem get_push_before (xs : Array UInt8) (x : UInt8) (i : Nat) (hi : i < xs.size) :
    (xs.push x)[i]'(by simp; omega) = xs[i] :=
  Array.getElem_push_lt hi

theorem decode_u32_le_put_u32_le_prefix_trailing (out tail : Array UInt8) (v : UInt32)
    (hsz : out.size + 4 + tail.size < 2 ^ 63) :
    decode_u32_le (wal_put_u32_le out v ++ tail) (Hiss.len out) =
      .ok (v, true, Hiss.len out + 4) := by
  let arr := wal_put_u32_le out v ++ tail
  have hlo : 0 ≤ (Hiss.len out).toInt := by
    rw [Hiss.len, int64_toInt_ofNat_lt (by omega)]; omega
  have hlen_out : (Hiss.len out).toInt = (out.size : Int) :=
    int64_toInt_ofNat_lt (by omega)
  have hsz_arr : arr.size = out.size + 4 + tail.size := by
    simp [arr, wal_put_u32_le_size]
  have hput_sz : (wal_put_u32_le out v).size = out.size + 4 := wal_put_u32_le_size out v
  have hget : ∀ k : Nat, (hk : k < 4) →
      arr[out.size + k]'(by omega) = (wal_put_u32_le out v)[out.size + k]'(by omega) := by
    intro k hk
    exact Array.getElem_append_left (by omega)
  change decode_u32_le arr (Hiss.len out) = _
  rw [decode_u32_le_at arr (Hiss.len out) hlo (by omega) (by omega)]
  have hp : (Hiss.len out).toInt.toNat = out.size := by omega
  simp only [hp]
  have h0 : arr[out.size]'(by omega) = (Hiss.cast (v &&& 0xFF) : UInt8) := by
    have := hget 0 (by omega)
    simp only [Nat.add_zero] at this
    rw [this]
    simp only [wal_put_u32_le, Id.run, pure, Pure.pure]
    rw [get_push_before _ _ _ (by simp only [Array.size_push]; omega),
        get_push_before _ _ _ (by simp only [Array.size_push]; omega),
        get_push_before _ _ _ (by simp only [Array.size_push]; omega),
        get_push_at _ _ _ rfl]
  have h1 : arr[out.size + 1]'(by omega) = (Hiss.cast ((Hiss.shr v 8) &&& 0xFF) : UInt8) := by
    rw [hget 1 (by omega)]
    simp only [wal_put_u32_le, Id.run, pure, Pure.pure]
    rw [get_push_before _ _ _ (by simp only [Array.size_push]; omega),
        get_push_before _ _ _ (by simp only [Array.size_push]; omega),
        get_push_at _ _ _ (by simp only [Array.size_push])]
  have h2 : arr[out.size + 2]'(by omega) = (Hiss.cast ((Hiss.shr v 16) &&& 0xFF) : UInt8) := by
    rw [hget 2 (by omega)]
    simp only [wal_put_u32_le, Id.run, pure, Pure.pure]
    rw [get_push_before _ _ _ (by simp only [Array.size_push]; omega),
        get_push_at _ _ _ (by simp only [Array.size_push])]
  have h3 : arr[out.size + 3]'(by omega) = (Hiss.cast ((Hiss.shr v 24) &&& 0xFF) : UInt8) := by
    rw [hget 3 (by omega)]
    simp only [wal_put_u32_le, Id.run, pure, Pure.pure]
    rw [get_push_at _ _ _ (by simp only [Array.size_push])]
  rw [h0, h1, h2, h3, u32_le_reassemble]

theorem decode_u32_le_put_u32_le_prefix (out : Array UInt8) (v : UInt32)
    (hsz : out.size + 4 < 2 ^ 63) :
    decode_u32_le (wal_put_u32_le out v) (Hiss.len out) =
      .ok (v, true, Hiss.len (wal_put_u32_le out v)) := by
  have h := decode_u32_le_put_u32_le_prefix_trailing out #[] v (by simp; omega)
  simp only [Array.append_empty] at h
  have hlo : 0 ≤ (Hiss.len out).toInt := by
    rw [Hiss.len, int64_toInt_ofNat_lt (by omega)]; omega
  have hlen_out : (Hiss.len out).toInt = (out.size : Int) :=
    int64_toInt_ofNat_lt (by omega)
  have hpos : Hiss.len out + 4 = Hiss.len (wal_put_u32_le out v) := by
    apply Int64.toBitVec_inj.mp
    apply BitVec.eq_of_toInt_eq
    change (Hiss.len out + 4).toInt = (Hiss.len (wal_put_u32_le out v)).toInt
    rw [show (4 : Int64) = Int64.ofNat 4 from rfl,
        int64_add_ofNat_toInt (Hiss.len out) 4 hlo (by omega),
        hlen_out, Hiss.len, wal_put_u32_le_size,
        int64_toInt_ofNat_lt (by omega)]
    omega
  rwa [hpos] at h

theorem wal_put_i64_le_size (out : Array UInt8) (v : Int64) :
    (wal_put_i64_le out v).size = out.size + 8 := by
  simp only [wal_put_i64_le, Id.run, pure, Pure.pure, wal_put_u32_le_size]

theorem wal_put_i64_le_prefix_eq (out : Array UInt8) (v : Int64) (i : Nat) (hi : i < out.size) :
    (wal_put_i64_le out v)[i]'(by rw [wal_put_i64_le_size]; omega) = out[i] := by
  simp only [wal_put_i64_le, Id.run, pure, Pure.pure]
  rw [wal_put_u32_le_prefix_eq _ _ i (by rw [wal_put_u32_le_size]; omega),
      wal_put_u32_le_prefix_eq out _ i hi]

theorem decode_i64_le_put_i64_le_prefix_trailing (out tail : Array UInt8) (v : Int64)
    (hsz : out.size + 8 + tail.size < 2 ^ 63) :
    decode_i64_le (wal_put_i64_le out v ++ tail) (Hiss.len out) =
      .ok (v, true, Hiss.len out + 8) := by
  have hc32 : UInt64.ofNat (32 % 64) = 32 := rfl
  let u : UInt64 := Hiss.cast v
  let lo : UInt32 := Hiss.cast (u &&& 0xFFFFFFFF)
  let hi : UInt32 := Hiss.cast ((Hiss.shr u 32) &&& 0xFFFFFFFF)
  let mid := wal_put_u32_le out lo
  have hmid_sz : mid.size = out.size + 4 := wal_put_u32_le_size out lo
  have harr_eq : wal_put_i64_le out v ++ tail = wal_put_u32_le mid hi ++ tail := rfl
  have hlo : 0 ≤ (Hiss.len out).toInt := by
    rw [Hiss.len, int64_toInt_ofNat_lt (by omega)]; omega
  have hlen_out : (Hiss.len out).toInt = (out.size : Int) :=
    int64_toInt_ofNat_lt (by omega)
  have hmid_len : Hiss.len out + 4 = Hiss.len mid := by
    apply Int64.toBitVec_inj.mp
    apply BitVec.eq_of_toInt_eq
    change (Hiss.len out + 4).toInt = (Hiss.len mid).toInt
    rw [show (4 : Int64) = Int64.ofNat 4 from rfl,
        int64_add_ofNat_toInt (Hiss.len out) 4 hlo (by omega),
        hlen_out, Hiss.len, hmid_sz, int64_toInt_ofNat_lt (by omega)]
    omega
  have hadd8 : Hiss.len mid + 4 = Hiss.len out + 8 := by
    apply Int64.toBitVec_inj.mp
    apply BitVec.eq_of_toInt_eq
    change (Hiss.len mid + 4).toInt = (Hiss.len out + 8).toInt
    rw [show (4 : Int64) = Int64.ofNat 4 from rfl,
        show (8 : Int64) = Int64.ofNat 8 from rfl,
        int64_add_ofNat_toInt (Hiss.len mid) 4 (by rw [Hiss.len, int64_toInt_ofNat_lt (by omega)]; omega)
          (by rw [Hiss.len, int64_toInt_ofNat_lt (by omega)]; omega),
        int64_add_ofNat_toInt (Hiss.len out) 8 hlo (by omega),
        Hiss.len, hmid_sz, int64_toInt_ofNat_lt (by omega), hlen_out]
    omega
  have hdec_lo : decode_u32_le (wal_put_u32_le mid hi ++ tail) (Hiss.len out) =
      .ok (lo, true, Hiss.len mid) := by
    let tail2 := (#[(Hiss.cast (hi &&& 0xFF) : UInt8),
                     (Hiss.cast ((Hiss.shr hi 8) &&& 0xFF) : UInt8),
                     (Hiss.cast ((Hiss.shr hi 16) &&& 0xFF) : UInt8),
                     (Hiss.cast ((Hiss.shr hi 24) &&& 0xFF) : UInt8)] : Array UInt8) ++ tail
    have hsplit : wal_put_u32_le mid hi ++ tail = mid ++ tail2 := by
      apply Array.toList_inj.mp
      simp [wal_put_u32_le, Id.run, pure, Pure.pure, tail2,
        Array.toList_append, Array.toList_push, List.append_assoc]
    rw [hsplit]
    have h := decode_u32_le_put_u32_le_prefix_trailing out tail2 lo (by
      simp [tail2]; omega)
    rwa [hmid_len] at h
  have hdec_hi : decode_u32_le (wal_put_u32_le mid hi ++ tail) (Hiss.len mid) =
      .ok (hi, true, Hiss.len mid + 4) :=
    decode_u32_le_put_u32_le_prefix_trailing mid tail hi (by omega)
  rw [harr_eq]
  unfold decode_i64_le
  dsimp only
  rw [hdec_lo]
  dsimp only [bind, Except.bind]
  rw [hdec_hi]
  dsimp only [bind, Except.bind, pure, Except.pure]
  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hadd8]
  congr 1; congr 1
  rw [← Int64.toBitVec_inj]
  simp only [u, lo, hi, cast_i64_u64_eq, cast_u64_i64_eq, cast_u64_u32_eq,
    cast_u32_u64_eq, shr_u64_nat_eq, shl_u64_nat_eq, hc32]
  bv_decide

theorem decode_i64_le_put_i64_le_prefix (out : Array UInt8) (v : Int64)
    (hsz : out.size + 8 < 2 ^ 63) :
    decode_i64_le (wal_put_i64_le out v) (Hiss.len out) =
      .ok (v, true, Hiss.len (wal_put_i64_le out v)) := by
  have h := decode_i64_le_put_i64_le_prefix_trailing out #[] v (by simp; omega)
  simp only [Array.append_empty] at h
  have hlo : 0 ≤ (Hiss.len out).toInt := by
    rw [Hiss.len, int64_toInt_ofNat_lt (by omega)]; omega
  have hlen_out : (Hiss.len out).toInt = (out.size : Int) :=
    int64_toInt_ofNat_lt (by omega)
  have hpos : Hiss.len out + 8 = Hiss.len (wal_put_i64_le out v) := by
    apply Int64.toBitVec_inj.mp
    apply BitVec.eq_of_toInt_eq
    change (Hiss.len out + 8).toInt = (Hiss.len (wal_put_i64_le out v)).toInt
    rw [show (8 : Int64) = Int64.ofNat 8 from rfl,
        int64_add_ofNat_toInt (Hiss.len out) 8 hlo (by omega),
        hlen_out, Hiss.len, wal_put_i64_le_size,
        int64_toInt_ofNat_lt (by omega)]
    omega
  rwa [hpos] at h

-- `decode_i64_le_short`: note that when 4..7 bytes remain, the first `decode_u32_le`
-- mutates `pos` to `pos + 4` before the second read fails.
theorem decode_i64_le_short_lt4 (src : Array UInt8) (pos : Int64)
    (h : pos.toInt < 0 ∨ (pos + 4).toInt > src.size) (hsz : src.size < 2 ^ 63) :
    decode_i64_le src pos = .ok (0, false, pos) := by
  unfold decode_i64_le
  dsimp only
  rw [decode_u32_le_short src pos h hsz]
  dsimp only [bind, Except.bind]
  rw [decode_u32_le_short src pos h hsz]
  simp [pure, Except.pure]

theorem decode_i64_le_short_4_to_7 (src : Array UInt8) (pos : Int64)
    (hlo : 0 ≤ pos.toInt) (hge4 : pos.toInt + 4 ≤ src.size)
    (hlt8 : src.size < pos.toInt + 8) (hmax : pos.toInt + 8 < 2 ^ 63)
    (hsz : src.size < 2 ^ 63) :
    decode_i64_le src pos = .ok (0, false, pos + 4) := by
  have ha4 : (pos + 4).toInt = pos.toInt + 4 := by
    simpa using int64_add_ofNat_toInt pos 4 hlo (by omega)
  have hshort2 : ((pos + 4) + 4).toInt > src.size := by
    have ha8 : ((pos + 4) + 4).toInt = pos.toInt + 8 := by
      have := int64_add_ofNat_toInt (pos + 4) 4 (by omega) (by omega)
      simpa [ha4, Int.add_assoc] using this
    omega
  unfold decode_i64_le
  dsimp only
  rw [decode_u32_le_at src pos hlo hge4 hsz]
  dsimp only [bind, Except.bind]
  rw [decode_u32_le_short src (pos + 4) (Or.inr hshort2) hsz]
  simp [pure, Except.pure]

theorem decode_i64_le_short (src : Array UInt8) (pos : Int64)
    (h : pos.toInt < 0 ∨ pos.toInt + 8 > src.size)
    (hmax : pos.toInt + 8 < 2 ^ 63) (hsz : src.size < 2 ^ 63) :
    ∃ pos', decode_i64_le src pos = .ok (0, false, pos') ∧ (pos' = pos ∨ pos' = pos + 4) := by
  by_cases hneg : pos.toInt < 0
  · exact ⟨pos, decode_i64_le_short_lt4 src pos (Or.inl hneg) hsz, Or.inl rfl⟩
  · have hlo : 0 ≤ pos.toInt := by omega
    by_cases h4 : pos.toInt + 4 ≤ src.size
    · exact ⟨pos + 4, decode_i64_le_short_4_to_7 src pos hlo h4 (by omega) hmax hsz, Or.inr rfl⟩
    · have ha4 : (pos + 4).toInt = pos.toInt + 4 := by
        simpa using int64_add_ofNat_toInt pos 4 hlo (by omega)
      exact ⟨pos, decode_i64_le_short_lt4 src pos (Or.inr (by omega)) hsz, Or.inl rfl⟩

-- Explicit `Int64`-wraparound bug in `decode_u32_le`:
-- for ANY buffer `src` (even `#[]`!) and ANY `pos ≥ 2 ^ 63 - 4`, `pos + 4` wraps negative,
-- bypassing the `(pos + 4) <= src.len` guard and aborting with `.error .outOfBounds`.
theorem decode_u32_le_int64_wrap_bug_empty :
    decode_u32_le #[] (Int64.ofNat (2 ^ 63 - 2)) = .error .outOfBounds := by
  decide

private theorem int64_add_small_wrap_or_inc (pos : Int64) (k : Nat)
    (hlo : 2 ^ 63 - 4 ≤ pos.toInt) (hk : k ≤ 4) :
    (pos + Int64.ofNat k).toInt =
      if pos.toInt + k < 2 ^ 63 then pos.toInt + k else pos.toInt + k - 2 ^ 64 := by
  have hhi : pos.toInt < 2 ^ 63 := int64_toInt_lt pos
  have hk_to : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat_lt (by omega)
  rw [Int64.toInt_add, hk_to]
  unfold Int.bmod
  have hmod : (pos.toInt + k) % (Int64.size : Int) = pos.toInt + k :=
    Int.emod_eq_of_lt (by omega) (by change pos.toInt + k < 2 ^ 64; omega)
  dsimp only
  rw [hmod]
  change (if pos.toInt + k < (2 ^ 64 + 1) / 2 then pos.toInt + k else pos.toInt + k - 2 ^ 64) = _
  split <;> split <;> omega

theorem decode_u32_le_int64_wrap_bug (src : Array UInt8) (pos : Int64)
    (hlo : 2 ^ 63 - 4 ≤ pos.toInt) (hsz : src.size < 2 ^ 63) :
    decode_u32_le src pos = .error .outOfBounds := by
  have hhi : pos.toInt < 2 ^ 63 := int64_toInt_lt pos
  have hlen : (Hiss.len src).toInt = (src.size : Int) := int64_toInt_ofNat_lt hsz
  have hp4_to : (pos + 4).toInt = pos.toInt + 4 - 2 ^ 64 := by
    have h4 := int64_add_small_wrap_or_inc pos 4 hlo (by omega)
    rw [ite_eq_right (by omega)] at h4
    exact h4
  have hge0 : pos >= 0 := by
    change (0 : Int64) ≤ pos
    exact Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 by decide]; omega)
  have hle4 : pos + 4 ≤ Hiss.len src := Int64.le_iff_toInt_le.mpr (by omega)
  have hget_oob : ∀ (p : Int64), (p.toInt < 0 ∨ src.size ≤ p.toInt.toNat) →
      Hiss.get src p = .error .outOfBounds := by
    intro p hp
    by_cases hneg : p.toInt < 0
    · exact Hiss.get_of_neg src p hneg
    · have hge : src.size ≤ p.toInt.toNat := by rcases hp with hn | hg <;> omega
      exact Hiss.get_of_ge src p (by omega) hge
  unfold decode_u32_le
  simp only [hge0, hle4, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : pos.toInt.toNat < src.size
  · rw [Hiss.get_of_bounds src pos (by omega) h0]
    dsimp only [bind, Except.bind]
    have hp1 := int64_add_small_wrap_or_inc pos 1 hlo (by omega)
    by_cases h1 : 0 ≤ (pos + 1).toInt ∧ (pos + 1).toInt.toNat < src.size
    · rw [Hiss.get_of_bounds src (pos + 1) h1.1 h1.2]
      dsimp only [bind, Except.bind]
      have hp2 := int64_add_small_wrap_or_inc pos 2 hlo (by omega)
      by_cases h2 : 0 ≤ (pos + 2).toInt ∧ (pos + 2).toInt.toNat < src.size
      · rw [Hiss.get_of_bounds src (pos + 2) h2.1 h2.2]
        dsimp only [bind, Except.bind]
        have hp3 := int64_add_small_wrap_or_inc pos 3 hlo (by omega)
        have h3_bad : (pos + 3).toInt < 0 ∨ src.size ≤ (pos + 3).toInt.toNat := by
          by_cases hlt3 : pos.toInt + 3 < 2 ^ 63
          · right
            have h3eq : (pos + 3).toInt = pos.toInt + 3 := by
              rw [ite_eq_left (by omega)] at hp3
              exact hp3
            omega
          · left
            have h3eq : (pos + 3).toInt = pos.toInt + 3 - 2 ^ 64 := by
              rw [ite_eq_right (by omega)] at hp3
              exact hp3
            omega
        simp [hget_oob (pos + 3) h3_bad]
      · simp [hget_oob (pos + 2) (by omega)]
    · simp [hget_oob (pos + 1) (by omega)]
  · simp [hget_oob pos (Or.inr (by omega))]

-- `wal_crc32` fold characterization, vector theorems, append formula, and GF(2) linearity.
def crc32Step (crc : UInt32) : UInt32 :=
  (Hiss.shr crc 1) ^^^ (0xEDB88320 &&& (0 - (crc &&& 1)))

def crc32Byte (crc : UInt32) (b : UInt8) : UInt32 :=
  Nat.repeat crc32Step 8 (crc ^^^ (Hiss.cast b : UInt32))

def crc32Raw (crc : UInt32) (bs : List UInt8) : UInt32 :=
  bs.foldl crc32Byte crc

theorem crc32Step_xor_linear (x y : UInt32) :
    crc32Step (x ^^^ y) = crc32Step x ^^^ crc32Step y := by
  have hc1 : UInt32.ofNat (1 % 32) = 1 := rfl
  simp only [crc32Step, shr_u32_nat_eq, hc1]
  bv_decide

theorem crc32Byte_xor_linear (x y : UInt32) (b : UInt8) :
    crc32Byte (x ^^^ y) b = crc32Byte x b ^^^ crc32Byte y 0 := by
  have hrep : ∀ n (a c : UInt32),
      Nat.repeat crc32Step n (a ^^^ c) = Nat.repeat crc32Step n a ^^^ Nat.repeat crc32Step n c := by
    intro n
    induction n with
    | zero => intro a c; rfl
    | succ n ih =>
      intro a c
      simp only [Nat.repeat, ih, crc32Step_xor_linear]
  have h0 : (x ^^^ y) ^^^ (Hiss.cast b : UInt32) =
      (x ^^^ (Hiss.cast b : UInt32)) ^^^ (y ^^^ (Hiss.cast (0 : UInt8) : UInt32)) := by
    simp only [cast_u8_u32_eq]
    bv_decide
  unfold crc32Byte
  rw [h0, hrep]

private theorem forIn_list_id_foldl {α β : Type} (xs : List α) (init : β) (f : β → α → β) :
    (ForIn.forIn (m := Id) xs init (fun x acc => pure (ForInStep.yield (f acc x)))).run =
      xs.foldl f init := by
  induction xs generalizing init with
  | nil => simp [Id.run, pure, Pure.pure]
  | cons x rest ih =>
    rw [List.forIn_cons]
    exact ih (f init x)

private theorem crc32_inner_eq (crc : UInt32) :
    (ForIn.forIn (m := Id) [0 : Hiss.rangeCount 0 8] crc
      (fun _ c => pure (ForInStep.yield (crc32Step c)))).run = Nat.repeat crc32Step 8 crc := by
  have hrc : Hiss.rangeCount 0 8 = 8 := by decide
  rw [hrc, Std.Legacy.Range.forIn_eq_forIn_range', forIn_list_id_foldl]
  rfl

theorem wal_crc32_eq_foldl (data : Array UInt8) :
    wal_crc32 data = crc32Raw 0xFFFFFFFF data.toList ^^^ 0xFFFFFFFF := by
  unfold wal_crc32 crc32Raw
  have hstep : ∀ (b : UInt8) (crc : UInt32),
      (ForIn.forIn (m := Id) [0 : Hiss.rangeCount 0 8] (crc ^^^ (Hiss.cast b : UInt32))
        (fun _ c => pure (ForInStep.yield (crc32Step c)))).run = crc32Byte crc b := by
    intro b crc
    exact crc32_inner_eq (crc ^^^ (Hiss.cast b : UInt32))
  change (ForIn.forIn (m := Id) data (0xFFFFFFFF : UInt32)
    (fun b crc => do
      let crc := crc ^^^ (Hiss.cast b : UInt32)
      let crc ← ForIn.forIn [0 : Hiss.rangeCount 0 8] crc (fun _ c => pure (ForInStep.yield (crc32Step c)))
      pure (ForInStep.yield crc))).run ^^^ 0xFFFFFFFF = _
  congr 1
  rw [← Array.forIn_toList]
  have hfun : (fun (b : UInt8) (crc : UInt32) =>
      (do
        let crc := crc ^^^ (Hiss.cast b : UInt32)
        let crc ← ForIn.forIn (m := Id) [0 : Hiss.rangeCount 0 8] crc
          (fun _ c => pure (ForInStep.yield (crc32Step c)))
        pure (ForInStep.yield crc) : Id (ForInStep UInt32))) =
      (fun b crc => pure (ForInStep.yield (crc32Byte crc b))) := by
    funext b crc
    exact congrArg (fun r => (pure (ForInStep.yield r) : Id (ForInStep UInt32))) (hstep b crc)
  rw [hfun]
  exact forIn_list_id_foldl data.toList 0xFFFFFFFF crc32Byte

-- Fast kernel-reducible equivalent of `crc32Step`/`crc32Byte`/`crc32Raw` (avoids `Hiss.shr` unfolding depth).
def crc32StepFast (crc : UInt32) : UInt32 :=
  (crc >>> 1) ^^^ (0xEDB88320 &&& (0 - (crc &&& 1)))

def crc32ByteFast (crc : UInt32) (b : UInt8) : UInt32 :=
  let c0 := crc ^^^ (b.toUInt32)
  let c1 := crc32StepFast c0
  let c2 := crc32StepFast c1
  let c3 := crc32StepFast c2
  let c4 := crc32StepFast c3
  let c5 := crc32StepFast c4
  let c6 := crc32StepFast c5
  let c7 := crc32StepFast c6
  crc32StepFast c7

def crc32RawFast (crc : UInt32) (bs : List UInt8) : UInt32 :=
  bs.foldl crc32ByteFast crc

private theorem crc32Step_eq_fast (crc : UInt32) : crc32Step crc = crc32StepFast crc := by
  have hc1 : UInt32.ofNat (1 % 32) = 1 := rfl
  simp [crc32Step, crc32StepFast, shr_u32_nat_eq, hc1]

private theorem crc32Byte_eq_fast (crc : UInt32) (b : UInt8) :
    crc32Byte crc b = crc32ByteFast crc b := by
  have hcast : (Hiss.cast b : UInt32) = b.toUInt32 := by
    apply UInt32.eq_of_toBitVec_eq
    simp only [cast_u8_u32_eq]
    rfl
  simp only [crc32Byte, crc32ByteFast, Nat.repeat, crc32Step_eq_fast, hcast]

private theorem crc32Raw_eq_fast (crc : UInt32) (bs : List UInt8) :
    crc32Raw crc bs = crc32RawFast crc bs := by
  unfold crc32Raw crc32RawFast
  have hf : crc32Byte = crc32ByteFast := funext fun c => funext fun b => crc32Byte_eq_fast c b
  rw [hf]

theorem wal_crc32_empty : wal_crc32 #[] = 0 := by
  rw [wal_crc32_eq_foldl, crc32Raw_eq_fast]; decide

theorem wal_crc32_single_a : wal_crc32 #[97] = 0xE8B7BE43 := by
  rw [wal_crc32_eq_foldl, crc32Raw_eq_fast]; decide

theorem wal_crc32_rfc_123456789 :
    wal_crc32 #[49, 50, 51, 52, 53, 54, 55, 56, 57] = 0xCBF43926 := by
  rw [wal_crc32_eq_foldl, crc32Raw_eq_fast]
  have happ : ∀ c xs ys, crc32RawFast c (xs ++ ys) = crc32RawFast (crc32RawFast c xs) ys :=
    fun _ _ _ => List.foldl_append
  have h1 : crc32RawFast 0xFFFFFFFF [49, 50, 51, 52, 53] = 0x340AC5E3 := by decide
  have h2 : crc32RawFast 0x340AC5E3 [54, 55, 56, 57] = 0x340BC6D9 := by decide
  change crc32RawFast 0xFFFFFFFF ([49, 50, 51, 52, 53] ++ [54, 55, 56, 57]) ^^^ 0xFFFFFFFF = _
  rw [happ, h1, h2]
  decide

theorem wal_crc32_quick_brown_fox :
    wal_crc32 #[84, 104, 101, 32, 113, 117, 105, 99, 107, 32, 98, 114, 111, 119, 110, 32,
                102, 111, 120, 32, 106, 117, 109, 112, 115, 32, 111, 118, 101, 114, 32, 116,
                104, 101, 32, 108, 97, 122, 121, 32, 100, 111, 103] = 0x414FA339 := by
  rw [wal_crc32_eq_foldl, crc32Raw_eq_fast]
  have happ : ∀ c xs ys, crc32RawFast c (xs ++ ys) = crc32RawFast (crc32RawFast c xs) ys :=
    fun _ _ _ => List.foldl_append
  have h1 : crc32RawFast 0xFFFFFFFF [84, 104, 101, 32] = 0xFFF49DA4 := by decide
  have h2 : crc32RawFast 0xFFF49DA4 [113, 117, 105, 99] = 0x8B2DE38B := by decide
  have h3 : crc32RawFast 0x8B2DE38B [107, 32, 98, 114] = 0xF6167053 := by decide
  have h4 : crc32RawFast 0xF6167053 [111, 119, 110, 32] = 0x37E4D583 := by decide
  have h5 : crc32RawFast 0x37E4D583 [102, 111, 120, 32] = 0x774F8A1D := by decide
  have h6 : crc32RawFast 0x774F8A1D [106, 117, 109, 112] = 0x71A67F4B := by decide
  have h7 : crc32RawFast 0x71A67F4B [115, 32, 111, 118] = 0xD6234067 := by decide
  have h8 : crc32RawFast 0xD6234067 [101, 114, 32, 116] = 0x9E136872 := by decide
  have h9 : crc32RawFast 0x9E136872 [104, 101, 32, 108] = 0x90A4D2A8 := by decide
  have h10 : crc32RawFast 0x90A4D2A8 [97, 122, 121, 32] = 0x23D9A58A := by decide
  have h11 : crc32RawFast 0x23D9A58A [100, 111, 103] = 0xBEB05CC6 := by decide
  change crc32RawFast 0xFFFFFFFF
    ([84, 104, 101, 32] ++
     ([113, 117, 105, 99] ++
      ([107, 32, 98, 114] ++
       ([111, 119, 110, 32] ++
        ([102, 111, 120, 32] ++
         ([106, 117, 109, 112] ++
          ([115, 32, 111, 118] ++
           ([101, 114, 32, 116] ++
            ([104, 101, 32, 108] ++
             ([97, 122, 121, 32] ++ [100, 111, 103])))))))))) ^^^ 0xFFFFFFFF = _
  rw [happ, h1, happ, h2, happ, h3, happ, h4, happ, h5, happ, h6,
      happ, h7, happ, h8, happ, h9, happ, h10, h11]
  decide

theorem wal_crc32_single (b : UInt8) :
    wal_crc32 #[b] = crc32Byte 0xFFFFFFFF b ^^^ 0xFFFFFFFF := by
  rw [wal_crc32_eq_foldl]
  rfl

theorem wal_crc32_append (a b : Array UInt8) :
    wal_crc32 (a ++ b) = crc32Raw (wal_crc32 a ^^^ 0xFFFFFFFF) b.toList ^^^ 0xFFFFFFFF := by
  rw [wal_crc32_eq_foldl, wal_crc32_eq_foldl]
  have hx : (crc32Raw 0xFFFFFFFF a.toList ^^^ 0xFFFFFFFF) ^^^ 0xFFFFFFFF =
      crc32Raw 0xFFFFFFFF a.toList := by bv_decide
  rw [hx, Array.toList_append]
  unfold crc32Raw
  rw [List.foldl_append]

end HissAnserProofs.WalProps
