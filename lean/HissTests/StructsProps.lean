-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.Structs`, against what `goose run` prints.
import HissTests.Gen.Structs

namespace HissTests.StructsProps

open HissTests.Gen.Structs

-- Positional literals (goose run: `pair 3 true`, `wide -3 200 7`, `padded 1 515`, `layout 3`).
#guard (make_pair 3).a == 3 && (make_pair 3).b == true
#guard (widen (-3) 200).lo == -3 && (widen (-3) 200).hi == 200 && (widen (-3) 200).tag == 7
#guard (padded 1 515).a == 1 && (padded 1 515).b == 515
#guard layout_sum == .ok 3

-- `..` fields without a declared default take their type's default value
-- (goose run: `reader 1 0 0`, `outer 14`, `car 5`).
#guard reader.state == 1 && reader.err == 0 && reader.pos == 0
#guard outer_sum == .ok 14
#guard car_code == 5 && car.gear == Gear.Low
#guard outer.inner.v == 5 && outer.buf == #[0, 0, 0, 0] && outer.xs == #[0, 0, 0] && outer.name == #[]

-- Field defaults the structure declares, and a literal giving every field of a
-- struct whose other defaults it cannot declare (goose run: `keep 118`, `drop 7 10`;
-- drop_omit, which leaves those fields out, is skipped).
#guard keep_sum == 118 && keep.a == 11 && keep.s == Speed.Steady
#guard drop_sum drop_full == 7

-- Variant literals are constructor applications, and patterns match a payload with `..`
-- (goose run: `shape 1 2 3 true true true`).
#guard shape_kind (mk_circle 1) == 1 && shape_kind (mk_rect 3) == 2 && shape_kind Shape.Dot == 3
#guard mk_circle 2 == Shape.Circle 2 && mk_zero == Shape.Circle 0 && mk_rect 3 == Shape.Rect 3 2

end HissTests.StructsProps
