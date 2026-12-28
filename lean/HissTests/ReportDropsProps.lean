-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.ReportDrops`, against what `goose run` prints.
import HissTests.Gen.ReportDrops

namespace HissTests.ReportDropsProps

open HissTests.Gen.ReportDrops

-- Type aliases: declared for proofs to name, their uses written as what they name
-- (goose run: `meters 42`, `small 44`, `swap 2 1`, `scaled 7`).
#guard add_m 40 2 == 42
#guard small_of 300 == 44
#guard (swap { x := 1, y := 2 }).x == 2 && (swap { x := 1, y := 2 }).y == 1
#guard scaled_n { r := 2.5, n := 5 } == 7
example : Meters = Int64 := rfl
example : Point = Pt := rfl
example (a b : Meters) : add_m a b = a + b := rfl

-- Constants declared at their initializer's type, after the types they name
-- (goose run: `origin 7`, `mode 2`, `small 44`, `hex 51`, `zero 0`, `on true`).
#guard origin_sum == 7
#guard mode_code == 2
#guard small_plus == 44
#guard hex_at 3 == .ok 51
#guard zero_x == 0
#guard on == true
example : ORIGIN = { x := 3, y := 4 } := rfl
example : DEFAULT_MODE = Mode.Slow := rfl

end HissTests.ReportDropsProps
