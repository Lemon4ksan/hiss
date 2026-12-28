-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks and theorems over `HissTests.Gen.Basic`.
import HissTests.Gen.Basic

namespace HissTests.Props

open HissTests.Gen.Basic

#guard Gen.Basic.emod (-7) 3 == .ok 2
#guard tdiv (-7) 3 == .ok (-2)
#guard gcd 12 18 == .ok 6
#guard divmod 7 0 == .error .divByZero
#guard divmod 7 3 == .ok (2, 1)
#guard add 2147483647 1 == (-2147483648)
#guard abs_diff 3 10 == 7
#guard clamp 250 10 100 == 100
#guard clamp 5 20 10 == 20
#guard widen (-1) == (-1)
#guard trunc 300 == 44
#guard mix 0x12345678 0x0f0f0f0f == 3923430328
-- Widened to u64, the sum does not wrap at 32 bits.
#guard widen_ref 0 == (8589934590, 12)
-- Each call reaches the overload its argument's type names.
#guard vols 2 == 4008
-- 255 % 8, the literals typed as the i64 Goose computes them in.
#guard low_mask 3 == .ok 7
-- Across the chunks of a 260-element constant.
#guard big_at 255 == .ok 255 && big_at 256 == .ok 256 && big_at 259 == .ok 259
-- Self-assign keeps the call return value (matches goose run `99 99`).
#guard self_assign_ref 0 == (99, 99)
-- Struct names differing only in `_` reach distinct overloads.
#guard underscore_ovl 3 == 1323
-- Untyped literal expressions inside block, if, and unary casts.
#guard cast_block_mask 3 == .ok 7
#guard cast_if_mask 3 == .ok 7 && cast_if_mask 1 == .ok 1
#guard cast_tilde_shift 3 == 247
#guard cast_neg_bin == 253
-- Chunked array constant and struct named after Lean keywords.
#guard big_end_at 255 == .ok 255 && big_end_at 256 == .ok 256 && big_end_at 259 == .ok 259
#guard kw_struct_val 42 == 47

theorem self_assign_ref_returns_99 (c : Int64) : self_assign_ref c = (99, 99) := by
  simp [self_assign_ref, get4_i64]

theorem cast_if_mask_le_two (k : Int64) (h : ¬ (k > 2)) : cast_if_mask k = .ok 1 := by
  simp [cast_if_mask, h, Hiss.cast]
  rfl
-- Up to the capacity, then an abort, as in Goose.
#guard fill4 4 == .ok 4 && fill4 5 == .error .outOfBounds
-- Untyped integer constants are Int64 (UInt64 above i64.max), not Nat or Int:
-- -1 * 2^62 * 4 wraps to 0, 1 - 2 is below zero, -1 and 1 << 63 are negative.
#guard wraps_to_zero == true
#guard below_zero == true
#guard u64_max_positive == true
#guard neg_consts_below_zero == true
#guard wraps_after_if false == true

theorem emod_div_by_zero (a : Int32) : Gen.Basic.emod a 0 = .error .divByZero := by
  simp [Gen.Basic.emod, Hiss.emod]

theorem clamp_inverted_bounds (x lo hi : UInt8) (h : ¬ (lo <= hi)) : clamp x lo hi = lo := by
  simp [clamp, h]

end HissTests.Props
