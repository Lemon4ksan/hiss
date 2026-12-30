-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.GooseForms`, against what `goose run` prints.
import HissTests.Gen.GooseForms

namespace HissTests.GooseFormsProps

open HissTests.Gen.GooseForms

-- goose run: `quote 39 raw 6 9`, `picks 4 12`.
#guard quote_char == 39
#guard raw_spaces == #[97, 98, 10, 32, 32, 99]
#guard raw_blank.size == 9
#guard picked_arg == 4
#guard picked_elem == .ok 12

end HissTests.GooseFormsProps
