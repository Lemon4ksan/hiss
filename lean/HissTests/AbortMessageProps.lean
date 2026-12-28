-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.AbortMessage`.
import HissTests.Gen.AbortMessage

namespace HissTests.AbortMessageProps

open HissTests.Gen.AbortMessage

-- goose run: `checked 8 0`, `pick 3`, `classify 10 20`.
#guard checked 4 == .ok 8 && checked 0 == .ok 0
#guard pick 2 == .ok 3
#guard classify 0 == .ok 10 && classify 1 == .ok 20

-- Where Goose's `abort(msg)` ends the program, the translation is `Hiss.abort`.
#guard checked (-1) == .error .abort && pick 0 == .error .abort && classify 7 == .error .abort

end HissTests.AbortMessageProps
