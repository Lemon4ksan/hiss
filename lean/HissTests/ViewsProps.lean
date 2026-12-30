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

-- A slice local read after its array is written sees the write (goose run:
-- `views 50 50 50 502 50 503 502 351 50 50 6 53 8 307 51 50 50`).
#guard view_let == .ok 50 && view_direct == .ok 50 && view_whole == .ok 50
#guard view_sub == .ok 502 && view_rebound == .ok 50 && view_cursor == .ok 503
#guard view_grown == .ok 502 && view_grown_call == .ok 351 && view_field == .ok 50
#guard view_param #[1, 2, 3] == .ok (50, #[1, 50, 3]) && view_loop == .ok 6
#guard view_walked == .ok 53 && view_operand == .ok 8 && view_reader == .ok 307
#guard view_unread == .ok 51 && view_limited == .ok 50 && view_copied == .ok 50

-- A reference names its referent (goose run: `references 4 50 4 50 8`).
#guard ref_grown == 4 && ref_written == .ok 50 && ref_field == 4
#guard ref_addr == 50 && ref_value == 8

-- A slice held in a field, read through the holder (goose run: `holders 60 51 78`).
#guard holder_self == .ok 60 && holder_unwritten == .ok 51 && holder_buf == .ok 78

-- A write before a `break` or `continue` is seen after it, one before a
-- `return` by a `defer`, one in a branch that returns not after the `if`
-- (goose run: `exits 50 50 50 1 1 1`).
#guard view_break == .ok 50 && view_continue == .ok 50
#guard view_deferred 0 true == .ok 50 && view_deferred 0 false == .ok 1
#guard view_returned true == .ok 1 && view_returned false == .ok 1

end HissTests.ViewsProps
