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

end HissTests.ExpressionsProps
