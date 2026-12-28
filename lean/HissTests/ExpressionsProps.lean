-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.Expressions`: each value is what
-- `goose run tests/fixtures/expressions.goose` prints.
import HissTests.Gen.Expressions

namespace HissTests.ExpressionsProps

open HissTests.Gen.Expressions

-- A body ending in an `if` (goose run: `tail 98 0 true 121 0`); the untyped `var` in
-- its branch is an Int64 that wraps to 0.
#guard second_or_zero #[97, 98] == .ok 98 && second_or_zero #[97] == .ok 0
#guard tail_wraps true == true
#guard tail_index #[120, 121, 122] 1 == .ok 121 && tail_index #[120, 121, 122] 7 == .ok 0

-- Unsigned indices, slice bounds and counts (goose run: `index 65 9 3`); a u64 index
-- above i64.max is out of bounds, as `goose run` aborts on it.
#guard hex_digit 26 == .ok 65 && put_at #[1, 2, 3] 1 9 == .ok #[1, 9, 3]
#guard mid_len #[97, 98, 99, 100, 101, 102] 1 4 == .ok 3
#guard far #[97, 98, 99] == .error .outOfBounds

-- `copy` (goose run: `copy 34 15`).
#guard copies #[97, 98, 99] == 34 && moved { x := 1, y := 2 } == 15

-- Array literals no destination types (goose run: `array 8 1 0 true 4`): of Int64s,
-- which wrap, of UInt64s, of strings and of structs.
#guard first_even == .ok 8 && count_known #[116, 111] == 1 && count_known #[116] == 0
#guard wide_sum == 0 && lit_wraps == true && pt_sum == 4

end HissTests.ExpressionsProps
