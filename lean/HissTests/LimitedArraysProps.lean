-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.LimitedArrays`: what
-- `goose run` prints for tests/fixtures/limited_arrays.goose, and
-- `.error .outOfBounds` where Goose aborts ("limited array capacity exceeded").
import HissTests.Gen.LimitedArrays

namespace HissTests.LimitedArraysProps

open HissTests.Gen.LimitedArrays

def ab : Array UInt8 := #[97, 98]
def abc : Array UInt8 := #[97, 98, 99]

-- Built (goose run: `built 2 1 1`); past the capacity, Goose aborts.
#guard built ab == .ok 2 && built_let #[97] == .ok 1 && fits == 1
#guard built abc == .error .outOfBounds && built_let abc == .error .outOfBounds

-- Assigned (goose run: `assigned 2 2`).
#guard assigned ab == .ok 2 && assign_through #[] ab == .ok ab
#guard assigned abc == .error .outOfBounds && assign_through #[] abc == .error .outOfBounds
#guard field_assigned ab == .ok 2 && field_assigned abc == .error .outOfBounds

-- Passed by value, built in a literal (goose run: `passed 2 2 2`).
#guard passed ab == .ok 2 && in_literal #[97] == .ok 2
#guard passed abc == .error .outOfBounds && in_literal abc == .error .outOfBounds

-- Results (goose run: `results 2 1`).
#guard result ab == .ok ab && tail #[97] == .ok #[97]
#guard result abc == .error .outOfBounds && tail abc == .error .outOfBounds

-- Grown through a field (goose run: `grown 2 2`).
#guard field_grown 2 == .ok 2 && field_appended ab == .ok 2
#guard field_grown 3 == .error .outOfBounds && field_appended abc == .error .outOfBounds

end HissTests.LimitedArraysProps
