-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.Guards`: what `goose run`
-- prints for tests/fixtures/guards.goose. A guard skips the rest of its
-- block where its condition is false, unless its else leaves.
import HissTests.Gen.Guards

namespace HissTests.GuardsProps

open HissTests.Gen.Guards

-- In loops' bodies, nested, with jumps in the rest
-- (goose run: `loops 6 1245 12 20204 7`).
#guard evens 5 == .ok 6 && skip_three 5 == 1245 && until_three == 12
#guard nested 7 == .ok 20204 && rest_jumps 10 == 7

-- In a function's body, a branch and an arm (goose run: `branches 6 -1 4 -1
-- 5 30 10 20 30 5 9 7 9`).
#guard fallback 3 0 == 6 && fallback (-3) 0 == -1
#guard half 8 == .ok 4 && half 7 == .ok (-1) && classify 4 == 5 && classify (-3) == 30
#guard branch true false == 10 && branch true true == 20 && branch false true == 30
#guard arm 0 true == 5 && arm 1 false == 9 && arm 1 true == 7 && arm 2 false == 9

-- Elses that reach their end on some path, a guard that ends its block, an
-- else that aborts (goose run: `elses 103 5 42 100 5`; Goose aborts on a
-- negative argument).
#guard partial_leave 4 == 103 && partial_leave 6 == 5 && inner_break 4 == .ok 42
#guard last_guard 4 == 100 && checked 4 == .ok 5 && checked (-1) == .error .abort

-- Defers, `for &x` loops, a scope (goose run: `blocks 321 1 6 1 11 20 31 0
-- 300 400 33 30`).
#guard deferred true 0 == 321 && deferred false 0 == 1
#guard defer_guard true 0 == 6 && defer_guard false 0 == 1
#guard bump_odd #[1, 2, 3] == .ok #[11, 20, 31] && mark #[1, 2, 3] == #[0, 300, 400]
#guard «scoped» true == 33 && «scoped» false == 30

-- Conditions that may abort and that short-circuit (goose run:
-- `conditions 2 2`; Goose aborts on a division by zero).
#guard ratio #[1, 5, 9] 2 == .ok 2 && short #[1, 5, 9] == .ok 2
#guard ratio #[1, 5, 9] 0 == .error .divByZero

end HissTests.GuardsProps
