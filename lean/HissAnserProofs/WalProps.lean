-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Formal proofs over `HissAnserProofs.Gen.Wal` (translated from anser/storage/wal.goose).
import Std.Tactic.BVDecide
import HissAnserProofs.Gen.Wal

namespace HissAnserProofs.WalProps

open Hiss
open HissAnserProofs.Gen.Wal

-- Standard IEEE 802.3 CRC32 test vector: CRC32("123456789") = 0xCBF43926.
#guard wal_crc32 #[49, 50, 51, 52, 53, 54, 55, 56, 57] == 0xCBF43926
#guard wal_crc32 #[] == 0
#guard wal_put_u32_le #[] 0x04030201 == #[0x01, 0x02, 0x03, 0x04]
#guard decode_u32_le (wal_put_u32_le #[] 0xDEADBEEF) 0 == .ok (0xDEADBEEF, true, 4)
#guard decode_i64_le (wal_put_i64_le #[] (-123456789012345)) 0 == .ok (-123456789012345, true, 8)
#guard decode_u32_le #[1, 2, 3] 0 == .ok (0, false, 0)
#guard decode_u32_le #[1, 2, 3, 4] (-1) == .ok (0, false, -1)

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

end HissAnserProofs.WalProps
