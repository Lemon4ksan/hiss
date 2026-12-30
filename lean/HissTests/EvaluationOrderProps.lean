-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.EvaluationOrder`: what
-- `goose run` prints for tests/fixtures/evaluation_order.goose.
import HissTests.Gen.EvaluationOrder

namespace HissTests.EvaluationOrderProps

open HissTests.Gen.EvaluationOrder

-- An operand is read before the call to its right writes it
-- (goose run: `operands 1 12 12 12 2 22 7`).
#guard left_operand == 1 && right_operand == 12 && two_calls == 12
#guard len_operand == 12 && field_operand == 2 && call_operand == 7
#guard pop_operand == .ok 22

-- A by-value argument, field or element is a copy taken in turn; a slice
-- sees what a later argument writes (goose run: `arguments 1 5 500 1 1`).
#guard by_value_arg == 1 && builtin_arg == 5 && struct_fields == 1
#guard slice_arg == .ok 500 && array_elems == .ok 1

-- A later result does not change an earlier one (goose run: `results 1 2 0 1`).
#guard results == (1, 2) && scalar_results == (0, 1)

-- The destination first, a compound assignment's old value before its
-- right-hand side (goose run: `assignments 1 2099 301 34`).
#guard compound == 1 && field_compound == 2099 && self_assign == 34
#guard element_dest == .ok 301

-- Conditions (goose run: `conditions 2 5 10 true`).
#guard if_cond == 2 && while_cond == 5 && match_scrut == 10 && and_left == true

-- A range's start is read once, before its end, where hiss reads it in
-- each iteration (goose run: `loops 10 41 10`).
#guard range_start == 10 && range_start_call == 41 && range_start_u64 == 10

end HissTests.EvaluationOrderProps
