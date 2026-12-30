-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Ground-truth `#guard` checks for `Hiss.Prelude` against `docs/goose_spec.md` §6.2–6.3.
import Hiss.Prelude

namespace Hiss.Tests

-- Euclidean modulo (§6.2): -7 % 3 == 2, i64.min % -1 == 0
#guard Hiss.emod (-7 : Int32) (3 : Int32) == .ok (2 : Int32)
#guard Hiss.emod (Int64.minValue) (-1 : Int64) == .ok (0 : Int64)
#guard Hiss.emod (7 : Int32) (0 : Int32) == .error .divByZero

-- Truncating division (§6.2): -7 / 3 == -2, i64.min / -1 aborts, i32.min / -1 wraps
#guard Hiss.div (-7 : Int32) (3 : Int32) == .ok (-2 : Int32)
#guard Hiss.div (Int64.minValue) (-1 : Int64) == .error .overflow
#guard Hiss.div (Int32.minValue) (-1 : Int32) == .ok (Int32.minValue)
#guard Hiss.div (7 : UInt32) (0 : UInt32) == .error .divByZero

-- Shifts (§6.2): -7 >> 1 == -4, count masked modulo width
#guard Hiss.shr (-7 : Int32) 1 == (-4 : Int32)
#guard Hiss.shr (0x80000000 : UInt32) 1 == (0x40000000 : UInt32)
#guard Hiss.shl (1 : UInt32) 32 == (1 : UInt32)
#guard Hiss.shl (1 : UInt8) 3 == (8 : UInt8)

-- Casts (§6.3): wrapping release `as`/`as!` and checked debug `castChecked`
#guard (Hiss.cast (300 : Int64) : UInt8) == (44 : UInt8)
#guard (Hiss.cast (-1 : Int32) : Int64) == (-1 : Int64)
#guard (Hiss.castChecked (300 : Int64) : Res UInt8) == .error .castRange
#guard (Hiss.castChecked (200 : Int64) : Res UInt8) == .ok (200 : UInt8)
#guard (Hiss.castChecked (-1 : Int32) : Res UInt32) == .error .castRange
#guard (Hiss.cast (-1 : Int32) : UInt32) == (0xFFFFFFFF : UInt32)
#guard (Hiss.cast (0x123456789ABCDEF0 : Int64) : Int32) == (0x9ABCDEF0 : Int32)
#guard (Hiss.cast (0xAB : UInt8) : UInt16) == (0xAB : UInt16)
#guard (Hiss.cast (0x12AB : UInt16) : UInt8) == (0xAB : UInt8)
#guard (Hiss.cast (0xAB : UInt8) : UInt64) == (0xAB : UInt64)
#guard Hiss.div (Int8.minValue) (-1 : Int8) == .ok (Int8.minValue)

-- Debug checked arithmetic (§6.2)
#guard Hiss.addChecked (Int32.maxValue) (1 : Int32) == .error .overflow
#guard Hiss.addChecked (2 : Int32) (3 : Int32) == .ok (5 : Int32)
#guard Hiss.addChecked (0xFF : UInt8) (1 : UInt8) == .ok (0 : UInt8)
#guard Hiss.subChecked (Int32.minValue) (1 : Int32) == .error .overflow
#guard Hiss.mulChecked (Int16.maxValue) (2 : Int16) == .error .overflow
#guard Hiss.negChecked (Int32.minValue) == .error .overflow
#guard Hiss.divChecked (Int32.minValue) (-1 : Int32) == .error .overflow
#guard Hiss.divChecked (7 : Int32) (0 : Int32) == .error .divByZero

-- Slice/array length, bounds-checked indexing, subslices, and ranges (§6.5, §10.4)
#guard Hiss.len (#[10, 20, 30] : Array UInt8) == (3 : Int64)
#guard Hiss.get (#[10, 20, 30] : Array UInt8) 1 == .ok (20 : UInt8)
#guard Hiss.get (#[10, 20, 30] : Array UInt8) (-1) == .error .outOfBounds
#guard Hiss.get (#[10, 20, 30] : Array UInt8) 3 == .error .outOfBounds
#guard Hiss.slice (#[10, 20, 30, 40] : Array UInt8) 1 3 == .ok (#[20, 30] : Array UInt8)
#guard Hiss.slice (#[10, 20, 30] : Array UInt8) 2 1 == .error .outOfBounds
#guard Hiss.slice (#[10, 20, 30] : Array UInt8) (-1) 2 == .error .outOfBounds
#guard Hiss.slice (#[10, 20, 30] : Array UInt8) 0 4 == .error .outOfBounds
#guard Hiss.rangeCount 2 5 == 3
#guard Hiss.rangeCount 5 2 == 0
#guard Hiss.rangeCount (-2) 2 == 4

-- Scalar min/max and 64-bit bit intrinsics (Goose stdlib)
#guard Hiss.min (-1 : Int32) (5 : Int32) == (-1 : Int32)
#guard Hiss.max (-1 : Int32) (5 : Int32) == (5 : Int32)
#guard Hiss.min (10 : UInt32) (2 : UInt32) == (2 : UInt32)
#guard Hiss.max (10 : UInt32) (2 : UInt32) == (10 : UInt32)
#guard Hiss.clz (0 : UInt64) == (64 : Int64)
#guard Hiss.clz (1 : UInt64) == (63 : Int64)
#guard Hiss.clz (0xFFFFFFFF : UInt64) == (32 : Int64)
#guard Hiss.clz (0x8000000000000000 : UInt64) == (0 : Int64)
#guard Hiss.ctz (0 : UInt64) == (64 : Int64)
#guard Hiss.ctz (1 : UInt64) == (0 : Int64)
#guard Hiss.ctz (0x10 : UInt64) == (4 : Int64)
#guard Hiss.ctz (0x8000000000000000 : UInt64) == (63 : Int64)
#guard Hiss.popcount (0 : UInt64) == (0 : Int64)
#guard Hiss.popcount (0xFF : UInt64) == (8 : Int64)
#guard Hiss.popcount (0xFFFFFFFF : UInt64) == (32 : Int64)
#guard Hiss.popcount (0x12345 : UInt64) == (7 : Int64)
#guard Hiss.popcount (0xFFFFFFFFFFFFFFFF : UInt64) == (64 : Int64)

#guard Hiss.pop (#[10, 20, 30] : Array UInt8) == .ok (#[10, 20] : Array UInt8)
#guard Hiss.pop (#[] : Array UInt8) == .error .outOfBounds
#guard Hiss.set (#[1, 2, 3] : Array UInt8) 1 9 == .ok (#[1, 9, 3] : Array UInt8)
#guard Hiss.set (#[1, 2, 3] : Array UInt8) (-1) 9 == .error .outOfBounds
#guard Hiss.set (#[1, 2, 3] : Array UInt8) 3 9 == .error .outOfBounds
#guard Hiss.view (#[1, 2, 3] : Array UInt8) 1 3 == .ok ⟨1, 3⟩
#guard Hiss.view (#[1, 2, 3] : Array UInt8) 2 4 == .error .outOfBounds
#guard Hiss.view (#[1, 2, 3] : Array UInt8) 2 1 == .error .outOfBounds
#guard (Hiss.View.mk 1 3).of (#[1, 2, 3, 4] : Array UInt8) == #[2, 3]
#guard (Hiss.View.whole (#[1, 2, 3] : Array UInt8)).of (#[1, 2, 3, 4] : Array UInt8) == #[1, 2, 3]
#guard (Hiss.View.mk 1 3).sub (#[1, 2, 3, 4] : Array UInt8) 1 2 == .ok ⟨2, 3⟩
#guard (Hiss.View.mk 1 3).sub (#[1, 2, 3, 4] : Array UInt8) 1 3 == .error .outOfBounds
#guard Hiss.checkIndex (#[1, 2, 3] : Array UInt8) 2 == .ok ()
#guard Hiss.checkIndex (#[1, 2, 3] : Array UInt8) (-1) == .error .outOfBounds
#guard Hiss.checkIndex (#[1, 2, 3] : Array UInt8) 3 == .error .outOfBounds
#guard Hiss.resize (#[1, 2, 3] : Array UInt8) 2 == .ok (#[1, 2] : Array UInt8)
#guard Hiss.resize (#[1, 2] : Array UInt8) 4 == .ok (#[1, 2, 0, 0] : Array UInt8)
#guard Hiss.resize (#[1, 2] : Array UInt8) (-1) == .error .outOfBounds
#guard Hiss.toBounded (#[1, 2] : Array UInt8) 2 == .ok (#[1, 2] : Array UInt8)
#guard Hiss.toBounded (#[1, 2, 3] : Array UInt8) 2 == .error .outOfBounds
#guard Hiss.read_u64le (#[1, 2, 3, 4, 5, 6, 7, 8] : Array UInt8) 0 == ((0x0807060504030201 : UInt64), true)
#guard Hiss.read_u64le (#[1, 2, 3] : Array UInt8) 0 == ((0 : UInt64), false)
#guard Hiss.mulhi_u64 (0xFFFFFFFFFFFFFFFF : UInt64) 2 == (1 : UInt64)
#guard Hiss.mul_wide_u64 (0xFFFFFFFFFFFFFFFF : UInt64) 2 == ((0xFFFFFFFFFFFFFFFE : UInt64), (1 : UInt64))
#guard Hiss.clzAux 1 64 0 == 63
#guard Hiss.ctzAux 16 64 0 == 4
#guard Hiss.popcountAux 0x12345 64 0 == 7

-- Assert
#guard Hiss.assert true == .ok ()
#guard Hiss.assert false == .error .assertFailed

-- Abort, shrink/fill resize, popN, moveFrom, div_euclid, rem, CapArray
#guard (Hiss.abort : Res UInt8) == .error .abort
#guard Hiss.resizeShrink (#[1, 2, 3] : Array UInt8) 2 == .ok (#[1, 2] : Array UInt8)
#guard Hiss.resizeShrink (#[1, 2] : Array UInt8) 3 == .error .outOfBounds
#guard Hiss.resizeShrink (#[1, 2] : Array UInt8) (-1) == .error .outOfBounds
#guard Hiss.resizeFill (#[1, 2, 3] : Array UInt8) 2 9 == .ok (#[1, 2] : Array UInt8)
#guard Hiss.resizeFill (#[1, 2] : Array UInt8) 4 9 == .ok (#[1, 2, 9, 9] : Array UInt8)
#guard Hiss.resizeFill (#[1, 2] : Array UInt8) (-1) 9 == .error .outOfBounds
#guard Hiss.popN (#[1, 2, 3] : Array UInt8) 2 == .ok (#[1] : Array UInt8)
#guard Hiss.popN (#[1, 2, 3] : Array UInt8) 3 == .ok (#[] : Array UInt8)
#guard Hiss.popN (#[1, 2] : Array UInt8) 3 == .error .outOfBounds
#guard Hiss.popN (#[1, 2] : Array UInt8) (-1) == .error .outOfBounds
#guard Hiss.moveFrom (#[0, 0, 0] : Array UInt8) (#[1, 2, 3] : Array UInt8) == .ok (#[1, 2, 3] : Array UInt8)
#guard Hiss.moveFrom (#[0, 0] : Array UInt8) (#[1, 2, 3] : Array UInt8) == .error .outOfBounds
#guard Hiss.div_euclid (-7 : Int32) (3 : Int32) == .ok (-3 : Int32)
#guard Hiss.div_euclid (7 : Int32) (0 : Int32) == .error .divByZero
#guard Hiss.div_euclid (Int64.minValue) (-1 : Int64) == .error .overflow
#guard Hiss.div_euclid (Int32.minValue) (-1 : Int32) == .ok (Int32.minValue)
#guard Hiss.rem (-7 : Int32) (3 : Int32) == .ok (-1 : Int32)
#guard Hiss.rem (7 : Int32) (0 : Int32) == .error .divByZero
#guard Hiss.rem (Int64.minValue) (-1 : Int64) == .ok (0 : Int64)
#guard Hiss.pushCap (CapArray.empty (α := UInt8) 2) 7 == .ok ⟨#[7]⟩
#guard Hiss.pushCap (⟨#[7, 8]⟩ : CapArray UInt8 2) 9 == .error .outOfBounds
#guard Hiss.appendCap (⟨#[7]⟩ : CapArray UInt8 2) #[8] == .ok ⟨#[7, 8]⟩
#guard Hiss.appendCap (⟨#[7]⟩ : CapArray UInt8 2) #[8, 9] == .error .outOfBounds
#guard Hiss.resizeCap (⟨#[7]⟩ : CapArray UInt8 2) 2 0 == .ok ⟨#[7, 0]⟩
#guard Hiss.resizeCap (⟨#[7]⟩ : CapArray UInt8 2) 3 0 == .error .outOfBounds

-- Trips and bits (§6.2, §6.4): a counter's distance to its bound as a natural,
-- 0 past it; an integer's bits read unsigned
#guard Hiss.trips (2 : Int64) 7 == 5 && Hiss.trips (7 : Int64) 2 == 0
#guard Hiss.trips Int64.minValue Int64.maxValue == 2 ^ 64 - 1
#guard Hiss.trips (250 : UInt8) 255 == 5 && Hiss.trips (-3 : Int8) 3 == 6
#guard Hiss.bits (-1 : Int32) == 2 ^ 32 - 1 && Hiss.bits (5 : UInt16) == 5 && Hiss.bits (0 : Int8) == 0

-- The termination proofs of counted loops and decreasing recursion (§6.4, §7.8)
example (i n : Int64) (h : i < n) : Hiss.trips (i + 1) n < Hiss.trips i n := by hiss_up
example (i : UInt8) (h : i ≤ 9) : Hiss.trips (i + 1) 10 < Hiss.trips i 10 := by hiss_up
example (lo i : UInt32) (h : ¬(i ≤ lo)) : Hiss.trips lo (i - 1) < Hiss.trips lo i := by hiss_down
example (k : Int32) (h : k ≥ 0) : Hiss.trips (-1) (k - 1) < Hiss.trips (-1) k := by hiss_down
example (n : Int16) (h : ¬(n == 0) = true) : Hiss.bits (n - 1) < Hiss.bits n := by hiss_to_zero
example (n : UInt64) (h : ¬(!(n != 0)) = true) : Hiss.bits (n - 1) < Hiss.bits n := by hiss_to_zero
example (a b r : Int8) (h : Hiss.emod a b = .ok r) : Hiss.bits r < Hiss.bits b := by hiss_remainder
example (a b r : UInt32) (h : Hiss.emod a b = .ok r) : Hiss.bits r < Hiss.bits b := by hiss_remainder

end Hiss.Tests
