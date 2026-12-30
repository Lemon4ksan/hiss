-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.AbortOrder`: what
-- `goose run` prints for tests/fixtures/abort_order.goose, and, where two
-- checks fail, the abort Goose reports.
import HissTests.Gen.AbortOrder

namespace HissTests.AbortOrderProps

open HissTests.Gen.AbortOrder

-- In bounds (goose run: `assigned 50 60 9 106 50 50 50 30 7 50`).
#guard set_call 1 1 == .ok 50 && set_op 1 1 == .ok 60 && set_assert 1 true == .ok 9
#guard set_writer 1 6 == .ok 106 && set_field 1 1 == .ok 50 && set_growable 1 1 == .ok 50
#guard set_slice #[1, 2, 3] 1 1 == .ok (50, #[1, 50, 3]) && set_if 1 1 == .ok 30
#guard set_index 1 2 == .ok 7 && set_inner 1 1 1 == .ok 50

-- The index out of bounds and the right-hand side aborting: Goose reports
-- the index ("index 7 out of bounds").
#guard set_call 7 0 == .error .outOfBounds && set_op 7 0 == .error .outOfBounds
#guard set_assert 7 false == .error .outOfBounds && set_writer 7 0 == .error .outOfBounds
#guard set_field 7 0 == .error .outOfBounds && set_growable 7 0 == .error .outOfBounds
#guard set_slice #[1, 2, 3] 7 0 == .error .outOfBounds && set_if 7 0 == .error .outOfBounds
#guard set_inner 2 1 0 == .error .outOfBounds && set_inner 5 1 0 == .error .outOfBounds

-- Against another index out of bounds, either order gives `.outOfBounds`
-- (goose run: "index 7 out of bounds").
#guard set_index 7 9 == .error .outOfBounds && set_index 1 9 == .error .outOfBounds

-- The index in bounds: the right-hand side's abort ("division by zero",
-- "assert failed").
#guard set_call 1 0 == .error .divByZero && set_assert 1 false == .error .assertFailed
#guard set_inner 1 1 0 == .error .divByZero

-- Operands (goose run: `operands 5 5 5 2`); where both abort, the left one
-- ("index 7 out of bounds", "division by zero", "slice bounds out of range").
#guard get_div 1 2 == .ok 5 && div_get 1 2 == .ok 5 && call_get 1 2 == .ok 5 && slice_div 1 1 == .ok 2
#guard get_div 7 0 == .error .outOfBounds && div_get 7 0 == .error .divByZero
#guard call_get 7 0 == .error .divByZero && slice_div 5 0 == .error .outOfBounds

end HissTests.AbortOrderProps
