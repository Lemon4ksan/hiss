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

-- An aborting operand of an `if` in a literal (goose run: `lowered 122 0 99 7 124`):
-- the branch not taken is not evaluated, so an empty `s` does not abort.
#guard pick #[122] true == .ok { n := 1, b := 122 } && pick #[] false == .ok { n := 1, b := 0 }
#guard pick_two #[97, 98, 99] true == .ok { n := 97, b := 99 } && pick_two #[] false == .ok { n := 7, b := 1 }
#guard pick_two #[97] true == .error .outOfBounds && wrapped #[122] true == .ok 124
-- The same in a positional, a `..` and a variant literal (goose run:
-- `literals 122 0 122 0 false 9 1`).
#guard pick_pos #[122] true == .ok { n := 1, b := 122 } && pick_pos #[] false == .ok { n := 1, b := 0 }
#guard pick_rest #[122] true == .ok { a := 122, b := 0, c := false } && pick_rest #[] false == .ok { a := 9, b := 0, c := false }
#guard circle #[] false == .ok (Shape.Circle 1) && (circle #[5] true).map is_circle == .ok 1

end HissTests.ExpressionsProps
