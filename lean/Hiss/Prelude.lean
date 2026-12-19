-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Goose release-build scalar semantics for Lean 4 verification models.
-- Every operation cites its corresponding section in docs/goose_spec.md.

namespace Hiss

/-- Runtime abort reasons modeled by `Hiss.Res`.
See `docs/goose_spec.md` §6.2 (integer division/overflow) and §6.3 (conversions). -/
inductive Abort where
  | divByZero
  | overflow
  | castRange
  | assertFailed
  | abort
  deriving DecidableEq, Repr, Inhabited

/-- Result type for Goose functions that may abort (`docs/goose_spec.md` §6.2). -/
abbrev Res (α : Type) := Except Abort α

instance {α : Type} [DecidableEq α] : DecidableEq (Res α)
  | .ok a, .ok b =>
      match decEq a b with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro e; injection e with h'; exact h h')
  | .error a, .error b =>
      match decEq a b with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro e; injection e with h'; exact h h')
  | .ok _, .error _ => isFalse (by intro e; cases e)
  | .error _, .ok _ => isFalse (by intro e; cases e)

instance {α : Type} [BEq α] : BEq (Res α) where
  beq
    | .ok a, .ok b => a == b
    | .error e1, .error e2 => e1 == e2
    | _, _ => false

/-- Typeclass covering the eight fixed-width Goose integer types (`docs/goose_spec.md` §3.1, §6.2). -/
class GooseInt (α : Type) where
  width : Nat
  signed : Bool
  toInt : α → Int
  ofIntWrap : Int → α

instance : GooseInt Int8 where
  width := 8
  signed := true
  toInt := Int8.toInt
  ofIntWrap x := Int8.ofBitVec (BitVec.ofInt 8 x)

instance : GooseInt Int16 where
  width := 16
  signed := true
  toInt := Int16.toInt
  ofIntWrap x := Int16.ofBitVec (BitVec.ofInt 16 x)

instance : GooseInt Int32 where
  width := 32
  signed := true
  toInt := Int32.toInt
  ofIntWrap x := Int32.ofBitVec (BitVec.ofInt 32 x)

instance : GooseInt Int64 where
  width := 64
  signed := true
  toInt := Int64.toInt
  ofIntWrap x := Int64.ofBitVec (BitVec.ofInt 64 x)

instance : GooseInt UInt8 where
  width := 8
  signed := false
  toInt x := (x.toNat : Int)
  ofIntWrap x := UInt8.ofBitVec (BitVec.ofInt 8 x)

instance : GooseInt UInt16 where
  width := 16
  signed := false
  toInt x := (x.toNat : Int)
  ofIntWrap x := UInt16.ofBitVec (BitVec.ofInt 16 x)

instance : GooseInt UInt32 where
  width := 32
  signed := false
  toInt x := (x.toNat : Int)
  ofIntWrap x := UInt32.ofBitVec (BitVec.ofInt 32 x)

instance : GooseInt UInt64 where
  width := 64
  signed := false
  toInt x := (x.toNat : Int)
  ofIntWrap x := UInt64.ofBitVec (BitVec.ofInt 64 x)

/-- Shift-count conversion masked to `0..width-1` (`docs/goose_spec.md` §6.1, §6.2).
Separate from `GooseInt` so untyped numeric literals (defaulting to `Nat`) work directly. -/
class ShiftCount (β : Type) where
  toIntCount : β → Int

instance [GooseInt β] : ShiftCount β where
  toIntCount := GooseInt.toInt

instance : ShiftCount Nat where
  toIntCount n := (n : Int)

instance : ShiftCount Int where
  toIntCount x := x

/-- Truncating integer division (`docs/goose_spec.md` §6.2).
Aborts on division by zero in every build. At signed 64-bit width, `i64.min / -1`
aborts with `.overflow`; at narrower signed widths, `MIN / -1` wraps in release builds. -/
def div {α : Type} [GooseInt α] (a b : α) : Res α :=
  let ai := GooseInt.toInt a
  let bi := GooseInt.toInt b
  if bi == 0 then
    .error .divByZero
  else if GooseInt.signed α && GooseInt.width α == 64 && ai == -(2 ^ 63 : Int) && bi == -1 then
    .error .overflow
  else
    .ok (GooseInt.ofIntWrap (Int.tdiv ai bi))

/-- Euclidean integer remainder (`docs/goose_spec.md` §6.2).
Result lies in `[0, |b|)` for every integer type; aborts on zero divisor;
`i64.min % -1` yields `0`. -/
def emod {α : Type} [GooseInt α] (a b : α) : Res α :=
  let bi := GooseInt.toInt b
  if bi == 0 then
    .error .divByZero
  else
    .ok (GooseInt.ofIntWrap (Int.emod (GooseInt.toInt a) bi))

/-- Left shift with count masked modulo operand bit-width (`docs/goose_spec.md` §6.2). -/
def shl {α β : Type} [GooseInt α] [ShiftCount β] (a : α) (b : β) : α :=
  let w : Int := GooseInt.width α
  let k : Nat := (Int.emod (ShiftCount.toIntCount b) w).toNat
  GooseInt.ofIntWrap (GooseInt.toInt a * (2 ^ k : Nat))

/-- Right shift with count masked modulo operand bit-width (`docs/goose_spec.md` §6.2).
Uses floor division (`Int.fdiv`), giving arithmetic shift on signed types
(`-7 >> 1 == -4`) and logical shift on unsigned types. -/
def shr {α β : Type} [GooseInt α] [ShiftCount β] (a : α) (b : β) : α :=
  let w : Int := GooseInt.width α
  let k : Nat := (Int.emod (ShiftCount.toIntCount b) w).toNat
  GooseInt.ofIntWrap (Int.fdiv (GooseInt.toInt a) (2 ^ k : Nat))

/-- Wrapping integer cast (`docs/goose_spec.md` §6.3).
Models both `x as T` (in release builds) and `x as! T` (in every build). -/
def cast {α β : Type} [GooseInt α] [GooseInt β] (a : α) : β :=
  GooseInt.ofIntWrap (GooseInt.toInt a)

/-- Range-checked integer cast (`docs/goose_spec.md` §6.3).
Models `x as T` in debug builds, returning `.error .castRange` if value changes. -/
def castChecked {α β : Type} [GooseInt α] [GooseInt β] (a : α) : Res β :=
  let out : β := GooseInt.ofIntWrap (GooseInt.toInt a)
  if GooseInt.toInt out == GooseInt.toInt a then
    .ok out
  else
    .error .castRange

/-- Runtime assertion (`docs/goose_spec.md` §4.3 / §10 / built-in `assert`). -/
def assert (c : Bool) : Res Unit :=
  if c then .ok () else .error .assertFailed

@[simp]
theorem div_zero {α : Type} [GooseInt α] (a b : α) (h : GooseInt.toInt b = 0) :
    Hiss.div a b = .error .divByZero := by
  simp [Hiss.div, h]

@[simp]
theorem emod_zero {α : Type} [GooseInt α] (a b : α) (h : GooseInt.toInt b = 0) :
    Hiss.emod a b = .error .divByZero := by
  simp [Hiss.emod, h]

@[simp]
theorem assert_true : Hiss.assert true = .ok () := rfl

@[simp]
theorem assert_false : Hiss.assert false = .error .assertFailed := rfl

end Hiss
