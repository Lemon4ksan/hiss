-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.DefaultArgs`, against what `goose run` prints.
import HissTests.Gen.DefaultArgs

namespace HissTests.DefaultArgsProps

open HissTests.Gen.DefaultArgs

-- Calls that leave out defaulted parameters (goose run: `five 5000000000`,
-- `clip 45 shift 1073741825 label 7 zt 4003`,
-- `widen 8 level 15 ufcs 3 stmt 11 lowered true false`).
#guard five == 5000000000
#guard use_clip 100 == 45 && use_shift == 1073741825 && use_label == 7 && use_zt == 4003
#guard use_widen == 8 && use_level == 15 && use_ufcs 1 == 3
#guard use_stmt == .ok 11
#guard lowered 10 == .ok true && lowered (-1) == .ok false

end HissTests.DefaultArgsProps
