-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.StructNames`, against what `goose run` prints.
import HissTests.Gen.StructNames

namespace HissTests.StructNamesProps

open HissTests.Gen.StructNames

-- `h::Span` and `m::Span` are `h__Span` and `m__Span` everywhere (goose run: `both 7`).
#guard both == 7
#guard body_len ({ body := ({ pos := 2, «end» := 5 } : h__Span), code := 0 } : Resp) == 3
#guard mx (default : m__Span) == 0

end HissTests.StructNamesProps
