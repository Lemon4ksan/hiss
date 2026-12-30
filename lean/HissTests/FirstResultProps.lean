-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.FirstResult`: what
-- `goose run` prints for tests/fixtures/first_result.goose.
import HissTests.Gen.FirstResult

namespace HissTests.FirstResultProps

open HissTests.Gen.FirstResult

def b : Array UInt8 := #[1, 2, 0, 0, 0, 0, 0, 0]

-- Both results (goose run: `both 513 true 0 false`).
#guard both b == (513, true) && both_assigned #[1, 2] == (0, false)

-- The first, where one value goes (goose run: `first 513 1026 514 513 513 true`).
#guard first_let b == 513 && first_operand b == 1026 && first_arg b == 514
#guard first_assigned b == 513 && first_tail b == 513 && first_cond b == true

end HissTests.FirstResultProps
