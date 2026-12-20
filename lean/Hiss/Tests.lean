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

-- Slice/array length, bounds-checked indexing, and ranges (§6.5, §10.4)
#guard Hiss.len (#[10, 20, 30] : Array UInt8) == (3 : Int64)
#guard Hiss.get (#[10, 20, 30] : Array UInt8) 1 == .ok (20 : UInt8)
#guard Hiss.get (#[10, 20, 30] : Array UInt8) (-1) == .error .outOfBounds
#guard Hiss.get (#[10, 20, 30] : Array UInt8) 3 == .error .outOfBounds
#guard Hiss.rangeCount 2 5 == 3
#guard Hiss.rangeCount 5 2 == 0
#guard Hiss.rangeCount (-2) 2 == 4

-- Assert
#guard Hiss.assert true == .ok ()
#guard Hiss.assert false == .error .assertFailed

end Hiss.Tests
