-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.Views`: what `goose run`
-- prints for tests/fixtures/views.goose.
import HissTests.Gen.Views

namespace HissTests.ViewsProps

open HissTests.Gen.Views

-- A loop reads each element at its iteration, after the body's writes
-- to it (goose run: `walks 53 155 53 53 53 6 18 9 12 15 6`).
#guard walk_fixed == .ok 53 && walk_indexed == .ok 155 && walk_call == .ok 53
#guard walk_growable == .ok 53 && walk_field == .ok 53 && walk_other_field == 6
#guard walk_assigned == 18 && walk_nested == 9
#guard ref_doubled == .ok 12 && ref_len == .ok 15 && walk_unwritten == 6

end HissTests.ViewsProps
