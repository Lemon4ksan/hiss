-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.MutualRecursion`: what
-- `goose run` prints for tests/fixtures/mutual_recursion.goose. Each call
-- cycle of several functions is one `mutual` block of `partial def`s.
import HissTests.Gen.MutualRecursion

namespace HissTests.MutualRecursionProps

open HissTests.Gen.MutualRecursion

-- Two functions calling each other (goose run: `parity true true false`).
#guard is_even 10 == true && is_odd 7 == true && is_even 7 == false

-- A cycle that may abort, a cycle of four (goose run: `cycles 8 27 0`).
#guard collatz_up 6 0 == .ok 8 && r 5 == 27 && r 0 == 0

-- A cycle calling another, a reference parameter written back through a
-- cycle (goose run: `order 63 133`, `refs 32 12`).
#guard total 3 == 63 && ping 3 == 133
#guard down 2 0 == 32 && across 1 0 == 12

end HissTests.MutualRecursionProps
