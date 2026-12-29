-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.ArrayResults`, against what `goose run` prints.
import HissTests.Gen.ArrayResults

namespace HissTests.ArrayResultsProps

open HissTests.Gen.ArrayResults

private def bytes (s : String) : Array UInt8 := s.toUTF8.data

-- A growable byte array a function builds and returns (goose run: `letters abc []`,
-- `greeting hello [] 0`, `middle ell`, `trimmed [ab] []`, `stack ad`, `doubled xxyy`,
-- `digits 12 ab`; a slice or an index past the end aborts).
#guard letters 97 3 == bytes "abc" && letters 97 0 == #[]
#guard greeting == bytes "hello" && nothing == #[] && Hiss.len nothing == 0
#guard middle (bytes "hello") 1 4 == .ok (bytes "ell")
#guard middle (bytes "hello") 3 9 == .error .outOfBounds
#guard trimmed (bytes "ab  ") == .ok (bytes "ab") && trimmed (bytes "   ") == .ok #[]
#guard stack (bytes "ab-c-d") == .ok (bytes "ad")
#guard doubled (bytes "xy") == bytes "xxyy"
#guard take_digits #[] (bytes "a1b2") == (bytes "ab", bytes "12")

-- Callers binding, growing, appending, passing on, comparing, indexing and iterating
-- the array a call returns (goose run: `joined ab,cd`, `word 4 xyz! 3`, `refilled pqr`,
-- `hello true false`, `first 109`, `sum 294`, `with_digits 42ab`).
#guard joined (bytes "ab ") (bytes "cd  ") == .ok (bytes "ab,cd")
#guard letters_len 4 == 4 && shouted 3 == bytes "xyz!" && ls_in_greeting + 1 == 3
#guard refilled 3 == bytes "pqr"
#guard is_greeting (bytes "hello") == true && is_greeting (bytes "help") == false
#guard first_of 2 == .ok 109 && first_of 0 == .error .outOfBounds
#guard sum_of 3 == 294
#guard with_digits (bytes "a4b2") == bytes "42ab"

-- Several results, a growable byte array among them, received, assigned, forwarded
-- and dropped (goose run: `split ab cd true [cd:ab] []`, `swapped [yzx] []`,
-- `digit_count 3 122 304`, `after_eq xy true 2 -1`, `words one|two three 3`).
#guard split_at (bytes "ab=cd") 61 == (bytes "ab", bytes "cd", true)
#guard key_value (bytes "ab=cd") == bytes "cd:ab" && key_value (bytes "abcd") == #[]
#guard swapped (bytes "x,yz") == bytes "yzx" && swapped (bytes "xyz") == #[]
#guard digit_count (bytes "a1b22") == (3, bytes "122") && digits_marked (bytes "a1b22") == 304
#guard after_eq (bytes "=xy") == .ok (bytes "xy", true) && after_eq (bytes "xy") == .ok (#[], false)
#guard after_eq_len (bytes "=xy") == .ok 2 && after_eq_len (bytes "xy") == .ok (-1)
#guard take_word #[] (bytes "one two") == .ok (bytes "two", 3, bytes "one")
#guard words (bytes "one two three") == .ok (bytes "one|two three") && dropped (bytes "a=b") == 3

-- The result is a plain value: a caller's use of it unfolds to the callee's.
example : greeting = #[104, 101, 108, 108, 111] := rfl
example (n : Int64) : letters_len n = Hiss.len (letters 97 n) := rfl
example (s : Array UInt8) : is_greeting s = (greeting == s) := rfl
example (s : Array UInt8) : dropped s = Hiss.len s := rfl

end HissTests.ArrayResultsProps
