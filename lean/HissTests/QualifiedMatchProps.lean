-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.QualifiedMatch`.
import HissTests.Gen.QualifiedMatch

namespace HissTests.QualifiedMatchProps

open HissTests.Gen.QualifiedMatch

-- Patterns naming `codes::` constants compare against them (goose run: `code 2 1 0`,
-- `classify 1 1 2 3 4 5 0`); the first arm no longer takes every value.
#guard code (-2) == 2 && code (-1) == 1 && code 3 == 0
#guard [-1, -2, -5, -12, 15, 20, 3].map classify == [1, 1, 2, 3, 4, 5, 0]

end HissTests.QualifiedMatchProps
