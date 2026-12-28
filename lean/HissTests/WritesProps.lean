-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.Writes`.
import HissTests.Gen.Writes

namespace HissTests.WritesProps

open HissTests.Gen.Writes

-- `var` parameters are local copies (goose run: `var_params 2 10 2`).
#guard (bump { a := 1, b := 2 }).a == 2 && var_scalar 4 == 10
#guard trim_spaces (#[32, 32, 97, 98] : Array UInt8) == .ok 2

-- A `for &x` binder writes its element back, before `break`, `continue` and `return` too
-- (goose run: `zero 0`, `bump_until 3 20 3 8 4 9`, `add_index 10 21 32`, `first_big 6 2 6 5`).
#guard zero #[1, 2, 3, 4] == #[0, 0, 0, 0]
#guard bump_until #[1, 2, 7, 4, 9] 6 == (3, #[20, 3, 8, 4, 9])
#guard add_index #[10, 20, 30] == #[10, 21, 32]
#guard first_big #[1, 3, 5] == (6, #[2, 6, 5])
-- Through a field path (goose run: `bump_items 101 102 1`).
#guard (bump_items { top := 0, items := #[1, 2] }).items == #[101, 102]

-- Copies passed to mutable slice parameters, a loop that only reads, a pop through a field
-- (goose run: `copies 12 8 12 3`).
#guard owned_let == .ok 12 && by_value #[4, 5, 6] == .ok 8 && read_only 3 == 12
#guard pop_top { top := 0, items := #[1, 2] } == .ok 3

end HissTests.WritesProps
