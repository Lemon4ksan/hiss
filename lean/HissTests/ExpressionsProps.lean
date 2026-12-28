-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.Expressions`: each value is what
-- `goose run tests/fixtures/expressions.goose` prints.
import HissTests.Gen.Expressions

namespace HissTests.ExpressionsProps

open HissTests.Gen.Expressions

-- A body ending in an `if` (goose run: `tail 98 0 true 121 0`); the untyped `var` in
-- its branch is an Int64 that wraps to 0.
#guard second_or_zero #[97, 98] == .ok 98 && second_or_zero #[97] == .ok 0
#guard tail_wraps true == true
#guard tail_index #[120, 121, 122] 1 == .ok 121 && tail_index #[120, 121, 122] 7 == .ok 0

-- Unsigned indices, slice bounds and counts (goose run: `index 65 9 3`); a u64 index
-- above i64.max is out of bounds, as `goose run` aborts on it.
#guard hex_digit 26 == .ok 65 && put_at #[1, 2, 3] 1 9 == .ok #[1, 9, 3]
#guard mid_len #[97, 98, 99, 100, 101, 102] 1 4 == .ok 3
#guard far #[97, 98, 99] == .error .outOfBounds

-- `copy` (goose run: `copy 34 15`).
#guard copies #[97, 98, 99] == 34 && moved { x := 1, y := 2 } == 15

-- Array literals no destination types (goose run: `array 8 1 0 true 4`): of Int64s,
-- which wrap, of UInt64s, of strings and of structs.
#guard first_even == .ok 8 && count_known #[116, 111] == 1 && count_known #[116] == 0
#guard wide_sum == 0 && lit_wraps == true && pt_sum == 4

-- An aborting operand of an `if` in a literal (goose run: `lowered 122 0 99 7 124`):
-- the branch not taken is not evaluated, so an empty `s` does not abort.
#guard pick #[122] true == .ok { n := 1, b := 122 } && pick #[] false == .ok { n := 1, b := 0 }
#guard pick_two #[97, 98, 99] true == .ok { n := 97, b := 99 } && pick_two #[] false == .ok { n := 7, b := 1 }
#guard pick_two #[97] true == .error .outOfBounds && wrapped #[122] true == .ok 124
-- The same in a positional, a `..` and a variant literal (goose run:
-- `literals 122 0 122 0 false 9 1`).
#guard pick_pos #[122] true == .ok { n := 1, b := 122 } && pick_pos #[] false == .ok { n := 1, b := 0 }
#guard pick_rest #[122] true == .ok { a := 122, b := 0, c := false } && pick_rest #[] false == .ok { a := 9, b := 0, c := false }
#guard circle #[] false == .ok (Shape.Circle 1) && (circle #[5] true).map is_circle == .ok 1

-- Integers meeting floats, float-to-integer casts, floats from literals at f32, float `/`
-- and `%` (goose run: `float 1.0 -2 44 -8446744073709551616 0 1.5 1.2 0.5 16777216.0 -1.0 0.0625`).
#guard ratio 76 == 1.0 && whole (-2.9) == -2 && wrap_u8 300.7 == 44 && whole 1e19 == -8446744073709551616
#guard edges 0.0 == 0 && half32 3 == 1.5 && mix32 2.0 1 == 1.2 && quarter32 2.0 == 0.5
#guard near32 16777217 == 16777216.0 && fmod_neg (-7.0) 3.0 == -1.0 && halve 5 == 0.0625

-- A debug `as` from a float aborts where Goose's debug runtime does (`goose run --debug`:
-- "as conversion changes the value" for 3.5 as i32), and an f64 that is an integer the
-- target holds converts.
#guard (Hiss.floatToIntChecked (3.5 : Float) : Hiss.Res Int32) == .error .castRange
#guard (Hiss.floatToIntChecked (-1.0 : Float32) : Hiss.Res UInt8) == .error .castRange
#guard (Hiss.floatToIntChecked (255.0 : Float32) : Hiss.Res UInt8) == .ok 255
#guard (Hiss.floatToIntChecked (-0.0 : Float) : Hiss.Res UInt64) == .ok 0
-- fmod on what C's fmod gives bit for bit.
#guard (Hiss.fmod (1e300 : Float) 7e-300).toBits == 130120117858431932
#guard (Hiss.fmod (-1e-310 : Float) 3e-320).toBits == 9223372036854776643

-- Named constants at the type of their use (goose run: `named 9 7 1 2 0 1 2 3 7.5`):
-- 250 + 15 wraps at u8, ~0 is 255 at u8 and -1 at i8, -~4 is 5.
#guard add_sz 250 == 9 && add_neg 10 == 7 && scaled 0.5 == 7.5
#guard [255, 251, 3].map road8 == [1, 2, 0] && [-1, -5, 5].map roadi8 == [1, 2, 3]

-- Same-arity overloads (goose run: `overloads 4.0 3264 16 0.75 64`): an f32 argument
-- calls the f32 overload (width 32), an i32 one the i32 overload, a float literal the
-- f64 overload though the f32 one comes first.
#guard halves 3.0 5.0 == 4.0 && widths 1.0 2.0 == 3264 && doubles 3 5 == 16 && halved_lit 3.0 == 0.75
#guard literal_bits == 64

end HissTests.ExpressionsProps
