-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.LoopBreaks`: what
-- `goose run` prints for tests/fixtures/loop_breaks.goose. A `loop` that a
-- `break` leaves reaches its end: the block's defers and a `for &x` body's
-- write-back run after it.
import HissTests.Gen.LoopBreaks

namespace HissTests.LoopBreaksProps

open HissTests.Gen.LoopBreaks

-- Defers of a branch, a function's body and an arm, after a loop
-- (goose run: `defers 106 5 101 15 5`).
#guard in_branch true 0 == 106 && in_branch false 0 == 5 && at_end 0 == 101
#guard in_arm 0 0 == 15 && in_arm 1 0 == 5

-- The element written back after a loop ending a `for &x` body
-- (goose run: `write_back 11 21 103 203`).
#guard bump #[1, 2] == #[11, 21] && count_up #[1, 2] == #[103, 203]

-- Loops no `break` leaves (goose run: `never_falls 1003 3`).
#guard inner_break 3 0 == 1003 && returns_inside 2 == 3

end HissTests.LoopBreaksProps
