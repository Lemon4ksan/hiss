-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- extern fns as opaque declarations (tests/fixtures/externs.goose-next,
-- docs/goose_spec.md §7.10): what a proof may use of them, and that
-- evaluating one fails instead of running with a default.
import HissTests.Gen.Externs

namespace HissTests.ExternsProps

open HissTests.Gen.Externs

-- An opaque declaration takes no axiom: a constant of its type whose value
-- no proof can see.
/-- info: 'HissTests.Gen.Externs.rotl64' does not depend on any axioms -/
#guard_msgs in
#print axioms rotl64

/-- info: 'HissTests.Gen.Externs.clock_ns' does not depend on any axioms -/
#guard_msgs in
#print axioms clock_ns

-- A caller of an `extern pure fn` is a function of the opaque one, which a
-- proof uses as it is.
theorem mix_eq (x : UInt64) : mix x = rotl64 x 13 ^^^ x := rfl

theorem hyp_eq (a b : Float) : hyp a b = sqrt__f64 (a * a + b * b) := rfl

-- A structure and an inductive type as results: their derived Inhabited
-- instances are what an opaque of their type needs.
theorem span_len_eq (x : Int64) : span_len x = (widen x).hi - (widen x).lo := rfl

theorem goes_up_eq (x : Int64) : goes_up x = (dir_of (widen x) == Dir.Up) := rfl

/-- info: 'HissTests.ExternsProps.goes_up_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms goes_up_eq

-- Evaluating a pure extern, or what calls one, is refused when compiled:
-- Lean has no code for it, and none is made up.
/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'rotl64', which is 'noncomputable' -/
#guard_msgs in
#eval rotl64 1 2

/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'mix', which is 'noncomputable' -/
#guard_msgs in
#eval mix 1

-- A recursive caller as well: Lean has no `noncomputable partial def`, and
-- the section marks the one hiss writes.
/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'spin', which is 'noncomputable' -/
#guard_msgs in
#eval spin 3 1

-- An extern with effects throws when evaluated, naming itself, and so does
-- what calls it.
/-- error: hiss: extern fn clock_ns (C symbol gs_os_clock_ns) has no Lean implementation -/
#guard_msgs in
#eval clock_ns

/-- error: hiss: extern fn clock_ns (C symbol gs_os_clock_ns) has no Lean implementation -/
#guard_msgs in
#eval elapsed 5

/-- error: hiss: extern fn mul_wide (C symbol gslc_mul_wide) has no Lean implementation -/
#guard_msgs in
#eval mul128 2 3

/-- error: hiss: extern fn fill (C symbol gs_fill) has no Lean implementation -/
#guard_msgs in
#eval filled

/-- error: hiss: extern fn tick (C symbol m_tick) has no Lean implementation -/
#guard_msgs in
#eval ticks

-- A parameter named as its struct type (`tree: tree&`): the opaque's type is
-- written with arrows, which no parameter shadows.
/-- error: hiss: extern fn grow (C symbol gs_grow) has no Lean implementation -/
#guard_msgs in
#eval grown 3

-- What calls no extern computes as before, in the same module; popcount is
-- a builtin hiss models (Hiss.popcount). What goose run prints: 42 8 0.
#guard twice 21 == 42
#guard bits 0xff == 8
#guard bits 0 == 0

end HissTests.ExternsProps
