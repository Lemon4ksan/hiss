-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Goose release-build scalar semantics for Lean 4 verification models.
-- Every operation cites its corresponding section in docs/goose_spec.md.

namespace Hiss

/-- Runtime abort reasons modeled by `Hiss.Res`.
See `docs/goose_spec.md` §6.2 (integer division/overflow), §6.3 (conversions),
and §10.4 (slice/array bounds checks). -/
inductive Abort where
  | divByZero
  | overflow
  | castRange
  | outOfBounds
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

/-- The two Goose float types, `f32` and `f64`, as Lean's `Float32` and `Float`
(`docs/goose_spec.md` §3.1). Their arithmetic is Lean's IEEE-754 arithmetic; the
conversions below follow §6.3 exactly. -/
class GooseFloat (α : Type) where
  /-- The float nearest an integer, an infinity beyond the range (§6.3). -/
  ofInt : Int → α
  /-- The value as an `f64`, which holds every `f32` exactly. -/
  toFloat : α → Float
  /-- The float nearest an `f64`, an infinity beyond the range (§6.3). -/
  ofFloat : Float → α

instance : GooseFloat Float where
  ofInt := Float.ofInt
  toFloat x := x
  ofFloat x := x

instance : GooseFloat Float32 where
  ofInt := Float32.ofInt
  toFloat := Float32.toFloat
  ofFloat := Float.toFloat32

/-- A finite `f64` as `m * 2^e` with an integer `m`, read off its IEEE-754 bits, so
exactly; `none` for NaN and the infinities (`docs/goose_spec.md` §3.1). -/
def floatParts (f : Float) : Option (Int × Int) :=
  let bits := f.toBits
  let expo := ((bits >>> 52) &&& 0x7FF).toNat
  let frac := (bits &&& 0xFFFFFFFFFFFFF).toNat
  if expo == 0x7FF then none
  else
    let m : Int := if expo == 0 then frac else frac + 2 ^ 52
    some (if bits >>> 63 == 1 then -m else m, (if expo == 0 then 1 else (expo : Int)) - 1075)

/-- A finite `f64` truncated toward zero, and whether that dropped a fraction; `none`
for NaN and the infinities (`docs/goose_spec.md` §6.3). -/
def floatTrunc (f : Float) : Option (Int × Bool) :=
  (floatParts f).map fun (m, e) =>
    if e ≥ 0 then (m * 2 ^ e.toNat, true)
    else (m.tdiv (2 ^ (-e).toNat), m.tmod (2 ^ (-e).toNat) == 0)

/-- Float-to-integer conversion, `x as T` in release builds and `x as! T` in every build
(`docs/goose_spec.md` §6.3): truncate toward zero, then wrap into the target's width;
NaN and the infinities give 0, as Goose's runtime defines them. -/
def floatToInt {α β : Type} [GooseFloat α] [GooseInt β] (a : α) : β :=
  match floatTrunc (GooseFloat.toFloat a) with
  | some (t, _) => GooseInt.ofIntWrap t
  | none => GooseInt.ofIntWrap 0

/-- Float-to-integer conversion `x as T` in debug builds (`docs/goose_spec.md` §6.3):
`.error .castRange` unless the float is an integer that the target holds. -/
def floatToIntChecked {α β : Type} [GooseFloat α] [GooseInt β] (a : α) : Res β :=
  match floatTrunc (GooseFloat.toFloat a) with
  | some (t, true) =>
    let out : β := GooseInt.ofIntWrap t
    if GooseInt.toInt out == t then .ok out else .error .castRange
  | _ => .error .castRange

/-- Integer-to-float conversion, implicit or with `as` or `as!` (`docs/goose_spec.md`
§6.3): the float nearest the integer, never checked. -/
def intToFloat {α β : Type} [GooseInt α] [GooseFloat β] (a : α) : β :=
  GooseFloat.ofInt (GooseInt.toInt a)

/-- Float-to-float conversion (`docs/goose_spec.md` §6.3): `f32` to `f64` exactly, as
the implicit widening; `f64` to the nearest `f32`, an infinity beyond its range. -/
def floatCast {α β : Type} [GooseFloat α] [GooseFloat β] (a : α) : β :=
  GooseFloat.ofFloat (GooseFloat.toFloat a)

/-- C's `fmod` on `f64`, Goose's float `%` (`docs/goose_spec.md` §6.1, §6.2): `a -
trunc(a / b) * b`, which an `f64` holds exactly, so computed on integers; it has
`a`'s sign. NaN for a NaN, an infinite `a` or a zero `b`; `a` for an infinite `b`. -/
def fmod64 (a b : Float) : Float :=
  match floatParts a, floatParts b with
  | some (ma, ea), some (mb, eb) =>
    if mb == 0 then Float.nan
    else if ma == 0 then a
    else
      let e := min ea eb
      let r := (ma * 2 ^ (ea - e).toNat).tmod (mb * 2 ^ (eb - e).toNat)
      if r == 0 then (if ma < 0 then -0.0 else 0.0) else Float.scaleB (Float.ofInt r) e
  | some _, none => if b.isNaN then b else a
  | none, _ => Float.nan

/-- Goose's float `%` at either float type (`docs/goose_spec.md` §6.1): `fmod`, whose
exact result the type holds. -/
def fmod {α : Type} [GooseFloat α] (a b : α) : α :=
  GooseFloat.ofFloat (fmod64 (GooseFloat.toFloat a) (GooseFloat.toFloat b))

/-- Checked integer addition for debug-build semantics (`docs/goose_spec.md` §6.2).
Signed overflow aborts with `.overflow`; unsigned arithmetic wraps in every build. -/
def addChecked {α : Type} [GooseInt α] (a b : α) : Res α :=
  let res := GooseInt.toInt a + GooseInt.toInt b
  let out : α := GooseInt.ofIntWrap res
  if GooseInt.signed α && GooseInt.toInt out != res then
    .error .overflow
  else
    .ok out

/-- Checked integer subtraction for debug-build semantics (`docs/goose_spec.md` §6.2). -/
def subChecked {α : Type} [GooseInt α] (a b : α) : Res α :=
  let res := GooseInt.toInt a - GooseInt.toInt b
  let out : α := GooseInt.ofIntWrap res
  if GooseInt.signed α && GooseInt.toInt out != res then
    .error .overflow
  else
    .ok out

/-- Checked integer multiplication for debug-build semantics (`docs/goose_spec.md` §6.2). -/
def mulChecked {α : Type} [GooseInt α] (a b : α) : Res α :=
  let res := GooseInt.toInt a * GooseInt.toInt b
  let out : α := GooseInt.ofIntWrap res
  if GooseInt.signed α && GooseInt.toInt out != res then
    .error .overflow
  else
    .ok out

/-- Checked integer unary negation for debug-build semantics (`docs/goose_spec.md` §6.2). -/
def negChecked {α : Type} [GooseInt α] (a : α) : Res α :=
  let res := -GooseInt.toInt a
  let out : α := GooseInt.ofIntWrap res
  if GooseInt.signed α && GooseInt.toInt out != res then
    .error .overflow
  else
    .ok out

/-- Checked truncating division for debug-build semantics (`docs/goose_spec.md` §6.2).
Aborts on zero divisor and on signed `MIN / -1` at every signed width. -/
def divChecked {α : Type} [GooseInt α] (a b : α) : Res α :=
  let ai := GooseInt.toInt a
  let bi := GooseInt.toInt b
  if bi == 0 then
    .error .divByZero
  else
    let q := Int.tdiv ai bi
    let out : α := GooseInt.ofIntWrap q
    if GooseInt.signed α && GooseInt.toInt out != q then
      .error .overflow
    else
      .ok out

/-- Length of a slice or array as `Int64` (`docs/goose_spec.md` §10.4). -/
def len {α : Type} (a : Array α) : Int64 :=
  Int64.ofNat a.size

/-- Bounds-checked slice or array indexing (`docs/goose_spec.md` §10.4).
Returns `.error .outOfBounds` if `i < 0` or `i >= a.size`. -/
def get {α : Type} (a : Array α) (i : Int64) : Res α :=
  if h1 : 0 ≤ i.toInt then
    if h2 : i.toInt.toNat < a.size then
      .ok a[i.toInt.toNat]
    else
      .error .outOfBounds
  else
    .error .outOfBounds

/-- Bounds-checked subslice `a[lo..hi]` (`docs/goose_spec.md` §10.4).
Returns `.error .outOfBounds` if `lo < 0`, `hi < lo`, or `hi > a.size`. -/
def slice {α : Type} (a : Array α) (lo hi : Int64) : Res (Array α) :=
  if _ : 0 ≤ lo.toInt then
    if _ : lo.toInt ≤ hi.toInt then
      if _ : hi.toInt.toNat ≤ a.size then
        .ok (a.extract lo.toInt.toNat hi.toInt.toNat)
      else
        .error .outOfBounds
    else
      .error .outOfBounds
  else
    .error .outOfBounds

/-- A slice bound to a variable, held as a view of the array it was taken of
(`docs/goose_spec.md` §2, §3.10, §4.1): the bounds `[lo, hi)` it covers in that
array, checked where the slice was made. A slice retains its view, not a
snapshot of its contents (§2), so a translation reads its elements out of the
array as it is where the slice is used (`View.of`). While a view of a resizable
array is live the array does not shrink (§5.1, §5.2), so it still holds them. -/
structure View where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The elements a view covers in the array `a` as it is now (`docs/goose_spec.md`
§2, §3.10). -/
def View.of {α : Type} (v : View) (a : Array α) : Array α :=
  a.extract v.lo v.hi

/-- `a[lo..hi]` bound to a variable (`docs/goose_spec.md` §3.10, §10.4): its bounds
in `a`, checked as `Hiss.slice` checks them. -/
def view {α : Type} (a : Array α) (lo hi : Int64) : Res View :=
  if 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt.toNat ≤ a.size then
    .ok ⟨lo.toInt.toNat, hi.toInt.toNat⟩
  else
    .error .outOfBounds

/-- A whole array bound to a slice variable (`docs/goose_spec.md` §3.10): all of
it, at the length it has now. -/
def View.whole {α : Type} (a : Array α) : View :=
  ⟨0, a.size⟩

/-- `s[lo..hi]` of a slice variable `s` held as the view `v` of the array `a`
(`docs/goose_spec.md` §3.10, §10.4): bounds within `v.of a`, checked as
`Hiss.slice` checks them, as a view of `a`. -/
def View.sub {α : Type} (v : View) (a : Array α) (lo hi : Int64) : Res View :=
  if 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt.toNat ≤ (v.of a).size then
    .ok ⟨v.lo + lo.toInt.toNat, v.lo + hi.toInt.toNat⟩
  else
    .error .outOfBounds

/-- Minimum of two Goose integers (Goose `std::min`). -/
def min {α : Type} [LT α] [DecidableLT α] (a b : α) : α :=
  if b < a then b else a

/-- Maximum of two Goose integers (Goose `std::max`). -/
def max {α : Type} [LT α] [DecidableLT α] (a b : α) : α :=
  if a < b then b else a

/-- Bounds-checked pop from a byte buffer/array (`docs/goose_spec.md` §10.4).
Returns `.error .outOfBounds` if empty. -/
def pop {α : Type} (a : Array α) : Res (Array α) :=
  if a.size == 0 then
    .error .outOfBounds
  else
    .ok a.pop

def popcountAux (n : Nat) (fuel : Nat) (acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 => popcountAux (n >>> 1) f (acc + (n &&& 1))

def clzAux (n : Nat) (bit : Nat) (acc : Nat) : Nat :=
  match bit with
  | 0 => acc
  | b + 1 =>
      if (n >>> b) &&& 1 == 0 then clzAux n b (acc + 1) else acc

def ctzAux (n : Nat) (fuel : Nat) (acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
      if n &&& 1 == 0 then ctzAux (n >>> 1) f (acc + 1) else acc

/-- Count of set bits in a 64-bit unsigned integer (Goose `std::popcount`). -/
def popcount (x : UInt64) : Int64 :=
  Int64.ofNat (popcountAux x.toNat 64 0)

/-- Count of leading zero bits in a 64-bit unsigned integer; `64` for `0` (Goose `std::clz`). -/
def clz (x : UInt64) : Int64 :=
  Int64.ofNat (clzAux x.toNat 64 0)

/-- Count of trailing zero bits in a 64-bit unsigned integer; `64` for `0` (Goose `std::ctz`). -/
def ctz (x : UInt64) : Int64 :=
  Int64.ofNat (ctzAux x.toNat 64 0)

/-- Iteration count for a half-open `Int64` range `lo..hi` (`docs/goose_spec.md` §6.5).
Returns `0` when `hi <= lo`. -/
def rangeCount (lo hi : Int64) : Nat :=
  if hi.toInt ≤ lo.toInt then 0 else (hi.toInt - lo.toInt).toNat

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
theorem get_of_bounds {α : Type} (a : Array α) (i : Int64)
    (h1 : 0 ≤ i.toInt) (h2 : i.toInt.toNat < a.size) :
    Hiss.get a i = .ok a[i.toInt.toNat] := by
  unfold Hiss.get
  rw [dite_eq_left h1, dite_eq_left h2]

@[simp]
theorem get_of_neg {α : Type} (a : Array α) (i : Int64) (h : i.toInt < 0) :
    Hiss.get a i = .error .outOfBounds := by
  have h1 : ¬ (0 ≤ i.toInt) := by omega
  unfold Hiss.get
  rw [dite_eq_right h1]

@[simp]
theorem get_of_ge {α : Type} (a : Array α) (i : Int64)
    (h1 : 0 ≤ i.toInt) (h2 : a.size ≤ i.toInt.toNat) :
    Hiss.get a i = .error .outOfBounds := by
  have hn : ¬ (i.toInt.toNat < a.size) := by omega
  unfold Hiss.get
  rw [dite_eq_left h1, dite_eq_right hn]

@[simp]
theorem slice_of_bounds {α : Type} (a : Array α) (lo hi : Int64)
    (h1 : 0 ≤ lo.toInt) (h2 : lo.toInt ≤ hi.toInt) (h3 : hi.toInt.toNat ≤ a.size) :
    Hiss.slice a lo hi = .ok (a.extract lo.toInt.toNat hi.toInt.toNat) := by
  unfold Hiss.slice
  rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]

@[simp]
theorem pop_empty {α : Type} : Hiss.pop (#[] : Array α) = .error .outOfBounds := rfl

@[simp]
theorem pop_of_pos {α : Type} (a : Array α) (h : 0 < a.size) :
    Hiss.pop a = .ok a.pop := by
  have hne : a.size ≠ 0 := by omega
  simp [Hiss.pop, hne]

@[simp]
theorem rangeCount_of_le {lo hi : Int64} (h : hi.toInt ≤ lo.toInt) :
    Hiss.rangeCount lo hi = 0 := by
  simp [Hiss.rangeCount, h]

@[simp] theorem id_run_pure {α : Type} (x : α) : (pure x : Id α).run = x := rfl
@[simp] theorem id_run_cond {α : Type} (c : Bool) (t e : Id α) :
    (bif c then t else e).run = bif c then t.run else e.run := by cases c <;> rfl
@[simp] theorem id_run_ite {α : Type} (c : Prop) [Decidable c] (t e : Id α) :
    (if c then t else e).run = if c then t.run else e.run := by split <;> rfl

@[simp]
theorem assert_true : Hiss.assert true = .ok () := rfl

@[simp]
theorem assert_false : Hiss.assert false = .error .assertFailed := rfl

theorem int64_toInt_ofNat_lt {n : Nat} (h : n < 2 ^ 63) :
    (Int64.ofNat n).toInt = (n : Int) := by
  have h1 : (Int64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl
  rw [Int64.toInt, h1, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  unfold Int.bmod
  have hlt : (n : Int) % (2 ^ 64 : Nat) = (n : Int) := by
    rw [show (n : Int) % (2 ^ 64 : Nat) = ((n % 2 ^ 64 : Nat) : Int) by rfl, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  split <;> omega

@[simp] theorem popcount_zero : Hiss.popcount 0 = 0 := by decide
@[simp] theorem clz_zero : Hiss.clz 0 = 64 := by decide
@[simp] theorem ctz_zero : Hiss.ctz 0 = 64 := by decide

theorem popcountAux_le (n fuel acc : Nat) : popcountAux n fuel acc ≤ acc + fuel := by
  induction fuel generalizing n acc with
  | zero => simp [popcountAux]
  | succ f ih =>
      unfold popcountAux
      have hbit : n &&& 1 ≤ 1 := by
        rw [Nat.and_one_is_mod]
        omega
      have := ih (n >>> 1) (acc + (n &&& 1))
      omega

theorem clzAux_le (n bit acc : Nat) : clzAux n bit acc ≤ acc + bit := by
  induction bit generalizing acc with
  | zero => simp [clzAux]
  | succ b ih =>
      unfold clzAux
      split
      · have := ih (acc + 1); omega
      · omega

theorem ctzAux_le (n fuel acc : Nat) : ctzAux n fuel acc ≤ acc + fuel := by
  induction fuel generalizing n acc with
  | zero => simp [ctzAux]
  | succ f ih =>
      unfold ctzAux
      split
      · have := ih (n >>> 1) (acc + 1); omega
      · omega

theorem popcountAux_ge (n fuel acc : Nat) : acc ≤ popcountAux n fuel acc := by
  induction fuel generalizing n acc with
  | zero => simp [popcountAux]
  | succ f ih =>
      unfold popcountAux
      have := ih (n >>> 1) (acc + (n &&& 1))
      omega

theorem clzAux_ge (n bit acc : Nat) : acc ≤ clzAux n bit acc := by
  induction bit generalizing acc with
  | zero => simp [clzAux]
  | succ b ih =>
      unfold clzAux
      split
      · have := ih (acc + 1); omega
      · omega

theorem ctzAux_ge (n fuel acc : Nat) : acc ≤ ctzAux n fuel acc := by
  induction fuel generalizing n acc with
  | zero => simp [ctzAux]
  | succ f ih =>
      unfold ctzAux
      split
      · have := ih (n >>> 1) (acc + 1); omega
      · omega

theorem popcount_toInt_bounds (x : UInt64) :
    0 ≤ (Hiss.popcount x).toInt ∧ (Hiss.popcount x).toInt ≤ 64 := by
  have hle : popcountAux x.toNat 64 0 ≤ 64 := by simpa using popcountAux_le x.toNat 64 0
  have hval := int64_toInt_ofNat_lt (n := popcountAux x.toNat 64 0) (by omega)
  unfold Hiss.popcount
  rw [hval]
  omega

theorem clz_toInt_bounds (x : UInt64) :
    0 ≤ (Hiss.clz x).toInt ∧ (Hiss.clz x).toInt ≤ 64 := by
  have hle : clzAux x.toNat 64 0 ≤ 64 := by simpa using clzAux_le x.toNat 64 0
  have hval := int64_toInt_ofNat_lt (n := clzAux x.toNat 64 0) (by omega)
  unfold Hiss.clz
  rw [hval]
  omega

theorem ctz_toInt_bounds (x : UInt64) :
    0 ≤ (Hiss.ctz x).toInt ∧ (Hiss.ctz x).toInt ≤ 64 := by
  have hle : ctzAux x.toNat 64 0 ≤ 64 := by simpa using ctzAux_le x.toNat 64 0
  have hval := int64_toInt_ofNat_lt (n := ctzAux x.toNat 64 0) (by omega)
  unfold Hiss.ctz
  rw [hval]
  omega

private theorem clzAux_lt_of_bit (n bit k acc : Nat) (hk : k < bit)
    (hbit : (n >>> k) &&& 1 = 1) : clzAux n bit acc < acc + bit := by
  induction bit generalizing acc with
  | zero => omega
  | succ b ih =>
      unfold clzAux
      split
      · rename_i hzero
        have hne : k ≠ b := by
          intro heq
          subst heq
          simp [hbit] at hzero
        have := ih (acc + 1) (by omega)
        omega
      · omega

private theorem ctzAux_lt_of_bit (n fuel k acc : Nat) (hk : k < fuel)
    (hbit : (n >>> k) &&& 1 = 1) : ctzAux n fuel acc < acc + fuel := by
  induction fuel generalizing n k acc with
  | zero => omega
  | succ f ih =>
      unfold ctzAux
      split
      · rename_i hzero
        cases k with
        | zero =>
            simp at hbit
            simp [hbit] at hzero
        | succ k' =>
            have hsh : ((n >>> 1) >>> k') &&& 1 = 1 := by
              rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
              rw [show 2 ^ 1 * 2 ^ k' = 2 ^ (k' + 1) by rw [Nat.pow_succ]; omega]
              simpa [Nat.shiftRight_eq_div_pow] using hbit
            have := ih (n >>> 1) k' (acc + 1) (by omega) hsh
            omega
      · omega

private theorem popcountAux_pos_of_bit (n fuel k acc : Nat) (hk : k < fuel)
    (hbit : (n >>> k) &&& 1 = 1) : acc < popcountAux n fuel acc := by
  induction fuel generalizing n k acc with
  | zero => omega
  | succ f ih =>
      unfold popcountAux
      cases k with
      | zero =>
          simp at hbit
          have hge := popcountAux_ge (n >>> 1) f (acc + (n &&& 1))
          rw [Nat.and_one_is_mod] at hge ⊢
          omega
      | succ k' =>
          have hsh : ((n >>> 1) >>> k') &&& 1 = 1 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
            rw [show 2 ^ 1 * 2 ^ k' = 2 ^ (k' + 1) by rw [Nat.pow_succ]; omega]
            simpa [Nat.shiftRight_eq_div_pow] using hbit
          have hlt := ih (n >>> 1) k' (acc + (n &&& 1)) (by omega) hsh
          omega

private theorem exists_set_bit_lt (n width : Nat) (hpos : 0 < n) (hlt : n < 2 ^ width) :
    ∃ k, k < width ∧ (n >>> k) &&& 1 = 1 := by
  induction width generalizing n with
  | zero => simp at hlt; omega
  | succ w ih =>
      by_cases h0 : n &&& 1 = 1
      · exact ⟨0, by omega, by simpa using h0⟩
      · have hlt1 : n &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
        have hmod : n % 2 = 0 := by rw [← Nat.and_one_is_mod]; omega
        have hpos' : 0 < n / 2 := by omega
        have hlt' : n / 2 < 2 ^ w := by rw [Nat.pow_succ] at hlt; omega
        obtain ⟨k, hk, hkb⟩ := ih (n / 2) hpos' hlt'
        refine ⟨k + 1, by omega, ?_⟩
        rw [Nat.shiftRight_eq_div_pow, show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ]; omega,
            ← Nat.div_div_eq_div_mul]
        simpa [Nat.shiftRight_eq_div_pow] using hkb

private theorem uint64_toNat_pos_of_ne_zero (x : UInt64) (h : x ≠ 0) : 0 < x.toNat := by
  cases Nat.eq_zero_or_pos x.toNat with
  | inl hz =>
      apply absurd _ h
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      exact hz
  | inr hp => exact hp

theorem clz_lt_64_of_ne_zero (x : UInt64) (h : x ≠ 0) : (Hiss.clz x).toInt < 64 := by
  have hpos := uint64_toNat_pos_of_ne_zero x h
  obtain ⟨k, hk, hkb⟩ := exists_set_bit_lt x.toNat 64 hpos x.toBitVec.isLt
  have hlt : clzAux x.toNat 64 0 < 64 := by simpa using clzAux_lt_of_bit x.toNat 64 k 0 hk hkb
  have hval := int64_toInt_ofNat_lt (n := clzAux x.toNat 64 0) (by omega)
  unfold Hiss.clz
  rw [hval]
  omega

theorem ctz_lt_64_of_ne_zero (x : UInt64) (h : x ≠ 0) : (Hiss.ctz x).toInt < 64 := by
  have hpos := uint64_toNat_pos_of_ne_zero x h
  obtain ⟨k, hk, hkb⟩ := exists_set_bit_lt x.toNat 64 hpos x.toBitVec.isLt
  have hlt : ctzAux x.toNat 64 0 < 64 := by simpa using ctzAux_lt_of_bit x.toNat 64 k 0 hk hkb
  have hval := int64_toInt_ofNat_lt (n := ctzAux x.toNat 64 0) (by omega)
  unfold Hiss.ctz
  rw [hval]
  omega

theorem popcount_pos_of_ne_zero (x : UInt64) (h : x ≠ 0) : 0 < (Hiss.popcount x).toInt := by
  have hpos := uint64_toNat_pos_of_ne_zero x h
  obtain ⟨k, hk, hkb⟩ := exists_set_bit_lt x.toNat 64 hpos x.toBitVec.isLt
  have hlt : 0 < popcountAux x.toNat 64 0 := by
    simpa using popcountAux_pos_of_bit x.toNat 64 k 0 hk hkb
  have hle : popcountAux x.toNat 64 0 ≤ 64 := by simpa using popcountAux_le x.toNat 64 0
  have hval := int64_toInt_ofNat_lt (n := popcountAux x.toNat 64 0) (by omega)
  unfold Hiss.popcount
  rw [hval]
  omega

@[simp] theorem goose_int_toInt_u8 (x : UInt8) : GooseInt.toInt x = (x.toNat : Int) := rfl
@[simp] theorem goose_int_toInt_u16 (x : UInt16) : GooseInt.toInt x = (x.toNat : Int) := rfl
@[simp] theorem goose_int_toInt_u32 (x : UInt32) : GooseInt.toInt x = (x.toNat : Int) := rfl
@[simp] theorem goose_int_toInt_u64 (x : UInt64) : GooseInt.toInt x = (x.toNat : Int) := rfl
@[simp] theorem goose_int_toInt_i8 (x : Int8) : GooseInt.toInt x = x.toInt := rfl
@[simp] theorem goose_int_toInt_i16 (x : Int16) : GooseInt.toInt x = x.toInt := rfl
@[simp] theorem goose_int_toInt_i32 (x : Int32) : GooseInt.toInt x = x.toInt := rfl
@[simp] theorem goose_int_toInt_i64 (x : Int64) : GooseInt.toInt x = x.toInt := rfl

@[simp] theorem shift_count_nat (n : Nat) : ShiftCount.toIntCount n = (n : Int) := rfl
@[simp] theorem shift_count_u32 (x : UInt32) : ShiftCount.toIntCount x = (x.toNat : Int) := rfl
@[simp] theorem shift_count_u64 (x : UInt64) : ShiftCount.toIntCount x = (x.toNat : Int) := rfl
@[simp] theorem shift_count_i32 (x : Int32) : ShiftCount.toIntCount x = x.toInt := rfl
@[simp] theorem shift_count_i64 (x : Int64) : ShiftCount.toIntCount x = x.toInt := rfl

@[simp] theorem cast_u8_u16_eq (x : UInt8) :
    (Hiss.cast x : UInt16) = UInt16.ofBitVec (x.toBitVec.setWidth 16) := by
  apply UInt16.eq_of_toBitVec_eq
  change BitVec.ofInt 16 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 16
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

@[simp] theorem cast_u16_u8_eq (x : UInt16) :
    (Hiss.cast x : UInt8) = UInt8.ofBitVec (x.toBitVec.setWidth 8) := by
  apply UInt8.eq_of_toBitVec_eq
  change BitVec.ofInt 8 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 8
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

@[simp] theorem cast_u8_u32_eq (x : UInt8) :
    (Hiss.cast x : UInt32) = UInt32.ofBitVec (x.toBitVec.setWidth 32) := by
  apply UInt32.eq_of_toBitVec_eq
  change BitVec.ofInt 32 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 32
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

@[simp] theorem cast_u32_u8_eq (x : UInt32) :
    (Hiss.cast x : UInt8) = UInt8.ofBitVec (x.toBitVec.setWidth 8) := by
  apply UInt8.eq_of_toBitVec_eq
  change BitVec.ofInt 8 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 8
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

@[simp] theorem cast_u8_u64_eq (x : UInt8) :
    (Hiss.cast x : UInt64) = UInt64.ofBitVec (x.toBitVec.setWidth 64) := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 64
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

@[simp] theorem cast_u64_u8_eq (x : UInt64) :
    (Hiss.cast x : UInt8) = UInt8.ofBitVec (x.toBitVec.setWidth 8) := by
  apply UInt8.eq_of_toBitVec_eq
  change BitVec.ofInt 8 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 8
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

@[simp] theorem cast_u16_u32_eq (x : UInt16) :
    (Hiss.cast x : UInt32) = UInt32.ofBitVec (x.toBitVec.setWidth 32) := by
  apply UInt32.eq_of_toBitVec_eq
  change BitVec.ofInt 32 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 32
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

@[simp] theorem cast_u32_u16_eq (x : UInt32) :
    (Hiss.cast x : UInt16) = UInt16.ofBitVec (x.toBitVec.setWidth 16) := by
  apply UInt16.eq_of_toBitVec_eq
  change BitVec.ofInt 16 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 16
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

@[simp] theorem cast_u16_u64_eq (x : UInt16) :
    (Hiss.cast x : UInt64) = UInt64.ofBitVec (x.toBitVec.setWidth 64) := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 64
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

@[simp] theorem cast_u64_u16_eq (x : UInt64) :
    (Hiss.cast x : UInt16) = UInt16.ofBitVec (x.toBitVec.setWidth 16) := by
  apply UInt16.eq_of_toBitVec_eq
  change BitVec.ofInt 16 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 16
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

@[simp] theorem cast_u32_u64_eq (x : UInt32) :
    (Hiss.cast x : UInt64) = UInt64.ofBitVec (x.toBitVec.setWidth 64) := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 64
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

@[simp] theorem cast_u64_u32_eq (x : UInt64) :
    (Hiss.cast x : UInt32) = UInt32.ofBitVec (x.toBitVec.setWidth 32) := by
  apply UInt32.eq_of_toBitVec_eq
  change BitVec.ofInt 32 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 32
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

@[simp] theorem cast_i32_u32_eq (x : Int32) : (Hiss.cast x : UInt32) = UInt32.ofBitVec x.toBitVec := by
  change UInt32.ofBitVec (BitVec.ofInt 32 x.toBitVec.toInt) = UInt32.ofBitVec x.toBitVec
  rw [BitVec.ofInt_toInt]

@[simp] theorem cast_u32_i32_eq (x : UInt32) : (Hiss.cast x : Int32) = Int32.ofBitVec x.toBitVec := by
  change Int32.ofBitVec (BitVec.ofInt 32 (x.toNat : Int)) = Int32.ofBitVec x.toBitVec
  rw [BitVec.ofInt_natCast]
  apply congrArg Int32.ofBitVec
  apply BitVec.eq_of_toNat_eq
  simp

@[simp] theorem cast_i32_i64_eq (x : Int32) :
    (Hiss.cast x : Int64) = Int64.ofBitVec (x.toBitVec.signExtend 64) := by
  rw [← Int64.toBitVec_inj]
  change BitVec.ofInt 64 x.toBitVec.toInt = x.toBitVec.signExtend 64
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_signExtend_of_le (by omega)]
  have h1 := x.toBitVec.isLt
  rw [BitVec.toInt_eq_toNat_bmod]
  unfold Int.bmod
  dsimp only
  split <;> (try split) <;> omega

@[simp] theorem cast_i64_i32_eq (x : Int64) :
    (Hiss.cast x : Int32) = Int32.ofBitVec (x.toBitVec.setWidth 32) := by
  rw [← Int32.toBitVec_inj]
  change BitVec.ofInt 32 x.toBitVec.toInt = x.toBitVec.setWidth 32
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_bmod]
  have h1 := x.toBitVec.isLt
  unfold Int.bmod
  dsimp only
  split <;> omega

@[simp] theorem cast_i64_u64_eq (x : Int64) : (Hiss.cast x : UInt64) = UInt64.ofBitVec x.toBitVec := by
  change UInt64.ofBitVec (BitVec.ofInt 64 x.toBitVec.toInt) = UInt64.ofBitVec x.toBitVec
  rw [BitVec.ofInt_toInt]

@[simp] theorem cast_u64_i64_eq (x : UInt64) : (Hiss.cast x : Int64) = Int64.ofBitVec x.toBitVec := by
  change Int64.ofBitVec (BitVec.ofInt 64 (x.toNat : Int)) = Int64.ofBitVec x.toBitVec
  rw [BitVec.ofInt_natCast]
  apply congrArg Int64.ofBitVec
  apply BitVec.eq_of_toNat_eq
  simp

private theorem int_emod_nat_eq (n w : Nat) :
    ((n : Int).emod (w : Int)).toNat = n % w := by
  rw [show (n : Int).emod (w : Int) = (n : Int) % (w : Int) from rfl, ← Int.natCast_emod]
  rfl

private theorem int_fdiv_nat_eq (a b : Nat) :
    Int.fdiv (a : Int) (b : Int) = ((a / b : Nat) : Int) := by
  cases a with
  | zero => cases b <;> simp [Int.fdiv]
  | succ a' => cases b <;> simp [Int.fdiv]

@[simp] theorem shl_u32_nat_eq (x : UInt32) (n : Nat) :
    Hiss.shl x n = x <<< (UInt32.ofNat (n % 32)) := by
  apply UInt32.eq_of_toBitVec_eq
  change BitVec.ofInt 32 ((x.toNat : Int) * ((2 ^ ((n : Int).emod (32 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec <<< ((UInt32.ofNat (n % 32)).toBitVec % 32)
  rw [int_emod_nat_eq, ← Int.natCast_mul, BitVec.ofInt_natCast]
  have hm : ((UInt32.ofNat (n % 32)).toBitVec % 32).toNat = n % 32 := by
    change ((n % 32) % 2 ^ 32) % 32 = n % 32
    omega
  rw [BitVec.shiftLeft_eq', hm]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

@[simp] theorem shr_u32_nat_eq (x : UInt32) (n : Nat) :
    Hiss.shr x n = x >>> (UInt32.ofNat (n % 32)) := by
  apply UInt32.eq_of_toBitVec_eq
  change BitVec.ofInt 32 (Int.fdiv (x.toNat : Int) ((2 ^ ((n : Int).emod (32 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec >>> ((UInt32.ofNat (n % 32)).toBitVec % 32)
  rw [int_emod_nat_eq, int_fdiv_nat_eq, BitVec.ofInt_natCast]
  have hm : ((UInt32.ofNat (n % 32)).toBitVec % 32).toNat = n % 32 := by
    change ((n % 32) % 2 ^ 32) % 32 = n % 32
    omega
  rw [BitVec.ushiftRight_eq', hm]
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat / 2 ^ (n % 32) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.toBitVec.isLt
  simp [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt]

@[simp] theorem shl_u64_nat_eq (x : UInt64) (n : Nat) :
    Hiss.shl x n = x <<< (UInt64.ofNat (n % 64)) := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 ((x.toNat : Int) * ((2 ^ ((n : Int).emod (64 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec <<< ((UInt64.ofNat (n % 64)).toBitVec % 64)
  rw [int_emod_nat_eq, ← Int.natCast_mul, BitVec.ofInt_natCast]
  have hm : ((UInt64.ofNat (n % 64)).toBitVec % 64).toNat = n % 64 := by
    change ((n % 64) % 2 ^ 64) % 64 = n % 64
    omega
  rw [BitVec.shiftLeft_eq', hm]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

@[simp] theorem shr_u64_nat_eq (x : UInt64) (n : Nat) :
    Hiss.shr x n = x >>> (UInt64.ofNat (n % 64)) := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 (Int.fdiv (x.toNat : Int) ((2 ^ ((n : Int).emod (64 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec >>> ((UInt64.ofNat (n % 64)).toBitVec % 64)
  rw [int_emod_nat_eq, int_fdiv_nat_eq, BitVec.ofInt_natCast]
  have hm : ((UInt64.ofNat (n % 64)).toBitVec % 64).toNat = n % 64 := by
    change ((n % 64) % 2 ^ 64) % 64 = n % 64
    omega
  rw [BitVec.ushiftRight_eq', hm]
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat / 2 ^ (n % 64) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.toBitVec.isLt
  simp [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt]

@[simp] theorem shl_u64_u32_eq (x : UInt64) (b : UInt32) :
    Hiss.shl x b = x <<< (UInt64.ofNat (b.toNat % 64)) := by
  simpa [Hiss.shl, ShiftCount.toIntCount] using shl_u64_nat_eq x b.toNat

@[simp] theorem shr_u32_u32_eq (x : UInt32) (b : UInt32) :
    Hiss.shr x b = x >>> (UInt32.ofNat (b.toNat % 32)) := by
  simpa [Hiss.shr, ShiftCount.toIntCount] using shr_u32_nat_eq x b.toNat

/-- Bounds-checked array element update (`docs/goose_spec.md` §10.4).
Returns `.error .outOfBounds` if `i < 0` or `i >= a.size`. -/
def set {α : Type} (a : Array α) (i : Int64) (v : α) : Res (Array α) :=
  if _ : 0 ≤ i.toInt then
    if h2 : i.toInt.toNat < a.size then
      .ok (a.set i.toInt.toNat v h2)
    else
      .error .outOfBounds
  else
    .error .outOfBounds

@[simp] theorem set_neg {α : Type} (a : Array α) (i : Int64) (v : α) (h : i.toInt < 0) :
    Hiss.set a i v = .error .outOfBounds := by
  unfold Hiss.set
  have hn : ¬ (0 ≤ i.toInt) := by omega
  simp [hn]

@[simp] theorem set_of_bounds {α : Type} (a : Array α) (i : Int64) (v : α)
    (h1 : 0 ≤ i.toInt) (h2 : i.toInt.toNat < a.size) :
    Hiss.set a i v = .ok (a.set i.toInt.toNat v h2) := by
  unfold Hiss.set
  rw [dite_eq_left h1, dite_eq_left h2]

theorem size_of_set {α : Type} {a a' : Array α} {i : Int64} {v : α}
    (h : Hiss.set a i v = .ok a') : a'.size = a.size := by
  unfold Hiss.set at h
  split at h
  · split at h
    · cases h; simp
    · cases h
  · cases h

/-- The bounds check of an element assignment `a[i] = v`, which Goose makes
before the right-hand side runs (`docs/goose_spec.md` §2: assignment resolves
the destination first; §10.4). Returns `.error .outOfBounds` if `i < 0` or
`i >= a.size`, as `Hiss.set a i v` does. -/
def checkIndex {α : Type} (a : Array α) (i : Int64) : Res Unit :=
  if 0 ≤ i.toInt ∧ i.toInt.toNat < a.size then .ok () else .error .outOfBounds

@[simp] theorem checkIndex_of_bounds {α : Type} (a : Array α) (i : Int64)
    (h1 : 0 ≤ i.toInt) (h2 : i.toInt.toNat < a.size) :
    Hiss.checkIndex a i = .ok () := by
  unfold Hiss.checkIndex
  rw [if_pos ⟨h1, h2⟩]

@[simp] theorem checkIndex_neg {α : Type} (a : Array α) (i : Int64) (h : i.toInt < 0) :
    Hiss.checkIndex a i = .error .outOfBounds := by
  have hn : ¬ (0 ≤ i.toInt) := by omega
  unfold Hiss.checkIndex
  rw [if_neg (fun hc => hn hc.1)]

@[simp] theorem checkIndex_ge {α : Type} (a : Array α) (i : Int64)
    (h : a.size ≤ i.toInt.toNat) :
    Hiss.checkIndex a i = .error .outOfBounds := by
  have hn : ¬ (i.toInt.toNat < a.size) := by omega
  unfold Hiss.checkIndex
  rw [if_neg (fun hc => hn hc.2)]

/-- Resize an array/buffer to `n` elements, truncating or zero-filling (`docs/goose_spec.md` §10.4).
Returns `.error .outOfBounds` if `n < 0`. -/
def resize {α : Type} [Inhabited α] (a : Array α) (n : Int64) : Res (Array α) :=
  if _ : 0 ≤ n.toInt then
    let k := n.toInt.toNat
    if k ≤ a.size then
      .ok (a.extract 0 k)
    else
      .ok (a ++ Array.replicate (k - a.size) default)
  else
    .error .outOfBounds

@[simp] theorem resize_neg {α : Type} [Inhabited α] (a : Array α) (n : Int64) (h : n.toInt < 0) :
    Hiss.resize a n = .error .outOfBounds := by
  unfold Hiss.resize
  have hn : ¬ (0 ≤ n.toInt) := by omega
  simp [hn]

@[simp] theorem resize_le {α : Type} [Inhabited α] (a : Array α) (n : Int64)
    (h1 : 0 ≤ n.toInt) (h2 : n.toInt.toNat ≤ a.size) :
    Hiss.resize a n = .ok (a.extract 0 n.toInt.toNat) := by
  unfold Hiss.resize
  rw [dite_eq_left h1]
  exact ite_eq_left h2

@[simp] theorem resize_gt {α : Type} [Inhabited α] (a : Array α) (n : Int64)
    (h1 : 0 ≤ n.toInt) (h2 : a.size < n.toInt.toNat) :
    Hiss.resize a n = .ok (a ++ Array.replicate (n.toInt.toNat - a.size) default) := by
  unfold Hiss.resize
  rw [dite_eq_left h1]
  exact ite_eq_right (by omega)

/-- Little-endian `u64` read from a byte slice (`std`/`binary::read_u64le`).
Returns `(0, false)` when `pos < 0` or fewer than 8 bytes remain. -/
def read_u64le (src : Array UInt8) (pos : Int64) : UInt64 × Bool :=
  if _ : 0 ≤ pos.toInt then
    let p := pos.toInt.toNat
    if _ : p + 8 ≤ src.size then
      let b (k : Nat) (hk : k < 8) : UInt64 := (src[p + k]'(by omega)).toUInt64
      let v := b 0 (by decide) ||| (b 1 (by decide) <<< 8) ||| (b 2 (by decide) <<< 16)
               ||| (b 3 (by decide) <<< 24) ||| (b 4 (by decide) <<< 32)
               ||| (b 5 (by decide) <<< 40) ||| (b 6 (by decide) <<< 48)
               ||| (b 7 (by decide) <<< 56)
      (v, true)
    else
      (0, false)
  else
    (0, false)

/-- High 64 bits of the 128-bit unsigned product `a * b`. -/
def mulhi_u64 (a b : UInt64) : UInt64 :=
  UInt64.ofNat ((a.toNat * b.toNat) / 2 ^ 64)

/-- Full 64x64 -> 128-bit unsigned product returning `(lo, hi)`. -/
def mul_wide_u64 (a b : UInt64) : UInt64 × UInt64 :=
  let prod := a.toNat * b.toNat
  (UInt64.ofNat prod, UInt64.ofNat (prod / 2 ^ 64))

theorem mul_wide_u64_spec (a b : UInt64) :
    (Hiss.mul_wide_u64 a b).1.toNat + (Hiss.mul_wide_u64 a b).2.toNat * 2 ^ 64 = a.toNat * b.toNat := by
  unfold Hiss.mul_wide_u64
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha hb
  have hhi : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul hprod
  simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hhi]
  omega

-- ---------------------------------------------------------------------------
-- Additional spec operations (docs/goose_spec.md §3.3, §5.1, §6.2, §10.4)
-- ---------------------------------------------------------------------------

/-- Unconditional abort (`docs/goose_spec.md` §10 / built-in `abort`, `panic`). -/
def abort {α : Type} : Res α := .error .abort

@[simp] theorem abort_eq {α : Type} : (Hiss.abort : Res α) = .error .abort := rfl

/-- Shrink-only 1-arg `a.resize(n)` (`docs/goose_spec.md` §3.3).
Returns `.error .outOfBounds` if `n < 0` or `n > a.size`. -/
def resizeShrink {α : Type} (a : Array α) (n : Int64) : Res (Array α) :=
  if _ : 0 ≤ n.toInt then
    let k := n.toInt.toNat
    if _ : k ≤ a.size then
      .ok (a.extract 0 k)
    else
      .error .outOfBounds
  else
    .error .outOfBounds

/-- Fill 2-arg `a.resize(n, v)` (`docs/goose_spec.md` §3.3).
Truncates when `n <= a.size`, appends `v` copies when `n > a.size`, errors if `n < 0`. -/
def resizeFill {α : Type} (a : Array α) (n : Int64) (v : α) : Res (Array α) :=
  if _ : 0 ≤ n.toInt then
    let k := n.toInt.toNat
    if _ : k ≤ a.size then
      .ok (a.extract 0 k)
    else
      .ok (a ++ Array.replicate (k - a.size) v)
  else
    .error .outOfBounds

/-- `a.push(v)` on a bounded `T[..cap]` held as an `Array` (`docs/goose_spec.md` §3.3).
Returns `.error .outOfBounds` past the capacity, as Goose aborts. -/
def pushBounded {α : Type} (a : Array α) (v : α) (cap : Nat) : Res (Array α) :=
  if a.size < cap then .ok (a.push v) else .error .outOfBounds

/-- `a.append(xs)` on a bounded `T[..cap]` held as an `Array` (`docs/goose_spec.md` §3.3).
Returns `.error .outOfBounds` past the capacity, as Goose aborts. -/
def appendBounded {α : Type} (a : Array α) (xs : Array α) (cap : Nat) : Res (Array α) :=
  if a.size + xs.size ≤ cap then .ok (a ++ xs) else .error .outOfBounds

/-- `a.resize(n, v)` on a bounded `T[..cap]` held as an `Array` (`docs/goose_spec.md` §3.3):
`resizeFill`, and `.error .outOfBounds` past the capacity. -/
def resizeFillBounded {α : Type} (a : Array α) (n : Int64) (v : α) (cap : Nat) : Res (Array α) :=
  if n.toInt ≤ cap then resizeFill a n v else .error .outOfBounds

/-- A bounded `T[..cap]` built or assigned from an array of another kind, held as an
`Array` (`docs/goose_spec.md` §4.2, §4.4, §5.3): its elements, or `.error .outOfBounds`
past the capacity, as Goose aborts. -/
def toBounded {α : Type} (xs : Array α) (cap : Nat) : Res (Array α) :=
  if xs.size ≤ cap then .ok xs else .error .outOfBounds

/-- Remove the last `n` elements (`a.pop_n(n)`, `docs/goose_spec.md` §3.3).
Returns `.error .outOfBounds` if `n < 0` or `n > a.size`. -/
def popN {α : Type} (a : Array α) (n : Int64) : Res (Array α) :=
  if _ : 0 ≤ n.toInt then
    let k := n.toInt.toNat
    if _ : k ≤ a.size then
      .ok (a.extract 0 (a.size - k))
    else
      .error .outOfBounds
  else
    .error .outOfBounds

/-- Checked equal-length copy `dst.move_from(src)` (`docs/goose_spec.md` §3.3).
Aborts with `.outOfBounds` if `dst.size ≠ src.size`; returns `src` without clearing the source. -/
def moveFrom {α : Type} (dst src : Array α) : Res (Array α) :=
  if dst.size == src.size then
    .ok src
  else
    .error .outOfBounds

@[simp] theorem moveFrom_eq_len {α : Type} (dst src : Array α) (h : dst.size = src.size) :
    Hiss.moveFrom dst src = .ok src := by
  simp [Hiss.moveFrom, h]

@[simp] theorem moveFrom_ne_len {α : Type} (dst src : Array α) (h : dst.size ≠ src.size) :
    Hiss.moveFrom dst src = .error .outOfBounds := by
  simp [Hiss.moveFrom, h]

/-- Euclidean integer division (`docs/goose_spec.md` §6.2, `std::div_euclid`).
Aborts on zero divisor; at signed 64-bit width, `i64.min / -1` aborts with `.overflow`. -/
def div_euclid {α : Type} [GooseInt α] (a b : α) : Res α :=
  let ai := GooseInt.toInt a
  let bi := GooseInt.toInt b
  if bi == 0 then
    .error .divByZero
  else if GooseInt.signed α && GooseInt.width α == 64 && ai == -(2 ^ 63 : Int) && bi == -1 then
    .error .overflow
  else
    .ok (GooseInt.ofIntWrap (Int.ediv ai bi))

/-- Truncating integer remainder (`docs/goose_spec.md` §6.2, `std::rem`).
Aborts on zero divisor; result takes the sign of the dividend. -/
def rem {α : Type} [GooseInt α] (a b : α) : Res α :=
  let bi := GooseInt.toInt b
  if bi == 0 then
    .error .divByZero
  else
    .ok (GooseInt.ofIntWrap (Int.tmod (GooseInt.toInt a) bi))

/-- Fixed-capacity bounded vector `T[..cap]` (`docs/goose_spec.md` §3.3). -/
structure CapArray (α : Type) (cap : Nat) where
  data : Array α
  deriving DecidableEq, BEq, Repr, Inhabited

def CapArray.empty {α : Type} (cap : Nat) : CapArray α cap := ⟨#[]⟩

def CapArray.len {α : Type} {cap : Nat} (a : CapArray α cap) : Int64 := Hiss.len a.data

def CapArray.cap {α : Type} {cap : Nat} (_ : CapArray α cap) : Int64 := Int64.ofNat cap

/-- Bounds-checked `push` onto a fixed-capacity `T[..cap]` (`docs/goose_spec.md` §3.3). -/
def pushCap {α : Type} {cap : Nat} (a : CapArray α cap) (v : α) : Res (CapArray α cap) :=
  if a.data.size < cap then
    .ok ⟨a.data.push v⟩
  else
    .error .outOfBounds

/-- Bounds-checked `append` onto a fixed-capacity `T[..cap]` (`docs/goose_spec.md` §3.3). -/
def appendCap {α : Type} {cap : Nat} (a : CapArray α cap) (xs : Array α) : Res (CapArray α cap) :=
  if a.data.size + xs.size ≤ cap then
    .ok ⟨a.data ++ xs⟩
  else
    .error .outOfBounds

/-- Bounds-checked `resize(n, v)` on a fixed-capacity `T[..cap]` (`docs/goose_spec.md` §3.3). -/
def resizeCap {α : Type} {cap : Nat} (a : CapArray α cap) (n : Int64) (v : α) : Res (CapArray α cap) :=
  if _ : 0 ≤ n.toInt then
    let k := n.toInt.toNat
    if _ : k ≤ cap then
      if k ≤ a.data.size then
        .ok ⟨a.data.extract 0 k⟩
      else
        .ok ⟨a.data ++ Array.replicate (k - a.data.size) v⟩
    else
      .error .outOfBounds
  else
    .error .outOfBounds

-- ---------------------------------------------------------------------------
-- Reusable Int64, Res, division, and shift-count lemmas
-- ---------------------------------------------------------------------------

theorem int64_toInt_lt (p : Int64) : p.toInt < 2 ^ 63 := by
  have h := BitVec.toInt_lt (x := p.toBitVec)
  simpa only [Int64.toInt, Nat.reduceSub] using h

theorem int64_ge_neg (p : Int64) : -(2 ^ 63 : Int) ≤ p.toInt := by
  have h := p.toBitVec.isLt
  rw [Int64.toInt, BitVec.toInt_eq_toNat_bmod]
  unfold Int.bmod
  dsimp only
  split <;> omega

theorem int64_add_ofNat_toInt (p : Int64) (k : Nat)
    (hlo : 0 ≤ p.toInt) (hhi : p.toInt + k < 2 ^ 63) :
    (p + Int64.ofNat k).toInt = p.toInt + k := by
  have hk_to : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat_lt (by omega)
  rw [Int64.toInt_add, hk_to]
  unfold Int.bmod
  have hmod : (p.toInt + k) % (Int64.size : Int) = p.toInt + k :=
    Int.emod_eq_of_lt (by omega) (by change p.toInt + k < 2 ^ 64; omega)
  dsimp only
  rw [hmod]
  have hhalf : p.toInt + k < (Int64.size + 1) / 2 := by
    change p.toInt + k < (2 ^ 64 + 1) / 2; omega
  split <;> omega

theorem int64_sub_ofNat_toInt (p : Int64) (k : Nat)
    (hlo : 0 ≤ p.toInt - k) (hhi : p.toInt < 2 ^ 63) :
    (p - Int64.ofNat k).toInt = p.toInt - k := by
  have hk_to : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat_lt (by omega)
  rw [Int64.toInt_sub, hk_to]
  unfold Int.bmod
  have hmod : (p.toInt - k) % (Int64.size : Int) = p.toInt - k :=
    Int.emod_eq_of_lt (by omega) (by change p.toInt - k < 2 ^ 64; omega)
  dsimp only
  rw [hmod]
  have hhalf : p.toInt - k < (Int64.size + 1) / 2 := by
    change p.toInt - k < (2 ^ 64 + 1) / 2; omega
  split <;> omega

theorem int64_len_toInt {α : Type} (a : Array α) (h : a.size < 2 ^ 63) :
    (Hiss.len a).toInt = (a.size : Int) :=
  int64_toInt_ofNat_lt h

@[simp] theorem bind_ok {α β : Type} (a : α) (f : α → Res β) :
    (Except.ok a >>= f) = f a := rfl

@[simp] theorem bind_error {α β : Type} (e : Abort) (f : α → Res β) :
    (Except.error e >>= f) = .error e := rfl

@[simp] theorem assert_ok_iff (c : Bool) : Hiss.assert c = .ok () ↔ c = true := by
  cases c <;> simp [Hiss.assert]

theorem div_of_ne_zero_uint {α : Type} [GooseInt α] (a b : α)
    (hu : GooseInt.signed α = false) (hb : GooseInt.toInt b ≠ 0) :
    Hiss.div a b = .ok (GooseInt.ofIntWrap (Int.tdiv (GooseInt.toInt a) (GooseInt.toInt b))) := by
  simp [Hiss.div, hu, hb]

theorem emod_of_ne_zero_uint {α : Type} [GooseInt α] (a b : α)
    (hb : GooseInt.toInt b ≠ 0) :
    Hiss.emod a b = .ok (GooseInt.ofIntWrap (Int.emod (GooseInt.toInt a) (GooseInt.toInt b))) := by
  simp [Hiss.emod, hb]

@[simp] theorem shift_count_u8 (x : UInt8) : ShiftCount.toIntCount x = (x.toNat : Int) := rfl
@[simp] theorem shift_count_u16 (x : UInt16) : ShiftCount.toIntCount x = (x.toNat : Int) := rfl
@[simp] theorem shift_count_i8 (x : Int8) : ShiftCount.toIntCount x = x.toInt := rfl
@[simp] theorem shift_count_i16 (x : Int16) : ShiftCount.toIntCount x = x.toInt := rfl

-- ---------------------------------------------------------------------------
-- Additional cast bridges (BitVec & Int64/UIntW numeric projections)
-- ---------------------------------------------------------------------------

theorem cast_u8_i64_toInt (x : UInt8) : (Hiss.cast x : Int64).toInt = (x.toNat : Int) := by
  have h1 : (Hiss.cast x : Int64).toBitVec = BitVec.ofInt 64 (x.toNat : Int) := rfl
  rw [Int64.toInt, h1, BitVec.toInt_ofInt]
  have hx : x.toNat < 2 ^ 8 := x.toBitVec.isLt
  unfold Int.bmod
  have hmod : (x.toNat : Int) % (2 ^ 64 : Nat) = (x.toNat : Int) := by
    rw [show (x.toNat : Int) % (2 ^ 64 : Nat) = ((x.toNat % 2 ^ 64 : Nat) : Int) by rfl,
      Nat.mod_eq_of_lt (by omega)]
  dsimp only
  split <;> omega

theorem cast_u16_i64_toInt (x : UInt16) : (Hiss.cast x : Int64).toInt = (x.toNat : Int) := by
  have h1 : (Hiss.cast x : Int64).toBitVec = BitVec.ofInt 64 (x.toNat : Int) := rfl
  rw [Int64.toInt, h1, BitVec.toInt_ofInt]
  have hx : x.toNat < 2 ^ 16 := x.toBitVec.isLt
  unfold Int.bmod
  have hmod : (x.toNat : Int) % (2 ^ 64 : Nat) = (x.toNat : Int) := by
    rw [show (x.toNat : Int) % (2 ^ 64 : Nat) = ((x.toNat % 2 ^ 64 : Nat) : Int) by rfl,
      Nat.mod_eq_of_lt (by omega)]
  dsimp only
  split <;> omega

theorem cast_u32_i64_toInt (x : UInt32) : (Hiss.cast x : Int64).toInt = (x.toNat : Int) := by
  have h1 : (Hiss.cast x : Int64).toBitVec = BitVec.ofInt 64 (x.toNat : Int) := rfl
  rw [Int64.toInt, h1, BitVec.toInt_ofInt]
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  unfold Int.bmod
  have hmod : (x.toNat : Int) % (2 ^ 64 : Nat) = (x.toNat : Int) := by
    rw [show (x.toNat : Int) % (2 ^ 64 : Nat) = ((x.toNat % 2 ^ 64 : Nat) : Int) by rfl,
      Nat.mod_eq_of_lt (by omega)]
  dsimp only
  split <;> omega

theorem cast_i64_u8_toNat (x : Int64) (hlo : 0 ≤ x.toInt) (hhi : x.toInt < 2 ^ 8) :
    (Hiss.cast x : UInt8).toNat = x.toInt.toNat := by
  change (BitVec.ofInt 8 x.toInt).toNat = x.toInt.toNat
  rw [BitVec.toNat_ofInt]
  omega

theorem cast_i64_u16_toNat (x : Int64) (hlo : 0 ≤ x.toInt) (hhi : x.toInt < 2 ^ 16) :
    (Hiss.cast x : UInt16).toNat = x.toInt.toNat := by
  change (BitVec.ofInt 16 x.toInt).toNat = x.toInt.toNat
  rw [BitVec.toNat_ofInt]
  omega

theorem cast_i64_u32_toNat (x : Int64) (hlo : 0 ≤ x.toInt) (hhi : x.toInt < 2 ^ 32) :
    (Hiss.cast x : UInt32).toNat = x.toInt.toNat := by
  change (BitVec.ofInt 32 x.toInt).toNat = x.toInt.toNat
  rw [BitVec.toNat_ofInt]
  omega

@[simp] theorem cast_i8_u8_eq (x : Int8) : (Hiss.cast x : UInt8) = UInt8.ofBitVec x.toBitVec := by
  change UInt8.ofBitVec (BitVec.ofInt 8 x.toBitVec.toInt) = UInt8.ofBitVec x.toBitVec
  rw [BitVec.ofInt_toInt]

@[simp] theorem cast_u8_i8_eq (x : UInt8) : (Hiss.cast x : Int8) = Int8.ofBitVec x.toBitVec := by
  change Int8.ofBitVec (BitVec.ofInt 8 (x.toNat : Int)) = Int8.ofBitVec x.toBitVec
  rw [BitVec.ofInt_natCast]
  apply congrArg Int8.ofBitVec
  apply BitVec.eq_of_toNat_eq
  simp

@[simp] theorem cast_i16_u16_eq (x : Int16) : (Hiss.cast x : UInt16) = UInt16.ofBitVec x.toBitVec := by
  change UInt16.ofBitVec (BitVec.ofInt 16 x.toBitVec.toInt) = UInt16.ofBitVec x.toBitVec
  rw [BitVec.ofInt_toInt]

@[simp] theorem cast_u16_i16_eq (x : UInt16) : (Hiss.cast x : Int16) = Int16.ofBitVec x.toBitVec := by
  change Int16.ofBitVec (BitVec.ofInt 16 (x.toNat : Int)) = Int16.ofBitVec x.toBitVec
  rw [BitVec.ofInt_natCast]
  apply congrArg Int16.ofBitVec
  apply BitVec.eq_of_toNat_eq
  simp

@[simp] theorem cast_u8_i32_eq (x : UInt8) :
    (Hiss.cast x : Int32) = Int32.ofBitVec (x.toBitVec.setWidth 32) := by
  rw [← Int32.toBitVec_inj]
  change BitVec.ofInt 32 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 32
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

@[simp] theorem cast_i32_u8_eq (x : Int32) :
    (Hiss.cast x : UInt8) = UInt8.ofBitVec (x.toBitVec.setWidth 8) := by
  apply UInt8.eq_of_toBitVec_eq
  change BitVec.ofInt 8 x.toBitVec.toInt = x.toBitVec.setWidth 8
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_bmod]
  have h1 := x.toBitVec.isLt
  unfold Int.bmod
  dsimp only
  split <;> omega

@[simp] theorem cast_u16_i32_eq (x : UInt16) :
    (Hiss.cast x : Int32) = Int32.ofBitVec (x.toBitVec.setWidth 32) := by
  rw [← Int32.toBitVec_inj]
  change BitVec.ofInt 32 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 32
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

@[simp] theorem cast_i32_u16_eq (x : Int32) :
    (Hiss.cast x : UInt16) = UInt16.ofBitVec (x.toBitVec.setWidth 16) := by
  apply UInt16.eq_of_toBitVec_eq
  change BitVec.ofInt 16 x.toBitVec.toInt = x.toBitVec.setWidth 16
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_bmod]
  have h1 := x.toBitVec.isLt
  unfold Int.bmod
  dsimp only
  split <;> omega

theorem cast_u8_i64_eq (x : UInt8) :
    (Hiss.cast x : Int64) = Int64.ofBitVec (x.toBitVec.setWidth 64) := by
  rw [← Int64.toBitVec_inj]
  change BitVec.ofInt 64 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 64
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

theorem cast_i64_u8_eq (x : Int64) :
    (Hiss.cast x : UInt8) = UInt8.ofBitVec (x.toBitVec.setWidth 8) := by
  apply UInt8.eq_of_toBitVec_eq
  change BitVec.ofInt 8 x.toBitVec.toInt = x.toBitVec.setWidth 8
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_bmod]
  have h1 := x.toBitVec.isLt
  unfold Int.bmod
  dsimp only
  split <;> omega

theorem cast_u16_i64_eq (x : UInt16) :
    (Hiss.cast x : Int64) = Int64.ofBitVec (x.toBitVec.setWidth 64) := by
  rw [← Int64.toBitVec_inj]
  change BitVec.ofInt 64 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 64
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

theorem cast_i64_u16_eq (x : Int64) :
    (Hiss.cast x : UInt16) = UInt16.ofBitVec (x.toBitVec.setWidth 16) := by
  apply UInt16.eq_of_toBitVec_eq
  change BitVec.ofInt 16 x.toBitVec.toInt = x.toBitVec.setWidth 16
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_bmod]
  have h1 := x.toBitVec.isLt
  unfold Int.bmod
  dsimp only
  split <;> omega

theorem cast_u32_i64_eq (x : UInt32) :
    (Hiss.cast x : Int64) = Int64.ofBitVec (x.toBitVec.setWidth 64) := by
  rw [← Int64.toBitVec_inj]
  change BitVec.ofInt 64 (x.toBitVec.toNat : Int) = x.toBitVec.setWidth 64
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

theorem cast_i64_u32_eq (x : Int64) :
    (Hiss.cast x : UInt32) = UInt32.ofBitVec (x.toBitVec.setWidth 32) := by
  apply UInt32.eq_of_toBitVec_eq
  change BitVec.ofInt 32 x.toBitVec.toInt = x.toBitVec.setWidth 32
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_bmod]
  have h1 := x.toBitVec.isLt
  unfold Int.bmod
  dsimp only
  split <;> omega

@[simp] theorem cast_i8_i64_eq (x : Int8) :
    (Hiss.cast x : Int64) = Int64.ofBitVec (x.toBitVec.signExtend 64) := by
  rw [← Int64.toBitVec_inj]
  change BitVec.ofInt 64 x.toBitVec.toInt = x.toBitVec.signExtend 64
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_signExtend_of_le (by omega)]
  have h1 := x.toBitVec.isLt
  rw [BitVec.toInt_eq_toNat_bmod]
  unfold Int.bmod
  dsimp only
  split <;> (try split) <;> omega

@[simp] theorem cast_i16_i64_eq (x : Int16) :
    (Hiss.cast x : Int64) = Int64.ofBitVec (x.toBitVec.signExtend 64) := by
  rw [← Int64.toBitVec_inj]
  change BitVec.ofInt 64 x.toBitVec.toInt = x.toBitVec.signExtend 64
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_signExtend_of_le (by omega)]
  have h1 := x.toBitVec.isLt
  rw [BitVec.toInt_eq_toNat_bmod]
  unfold Int.bmod
  dsimp only
  split <;> (try split) <;> omega

@[simp] theorem cast_i8_i32_eq (x : Int8) :
    (Hiss.cast x : Int32) = Int32.ofBitVec (x.toBitVec.signExtend 32) := by
  rw [← Int32.toBitVec_inj]
  change BitVec.ofInt 32 x.toBitVec.toInt = x.toBitVec.signExtend 32
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_signExtend_of_le (by omega)]
  have h1 := x.toBitVec.isLt
  rw [BitVec.toInt_eq_toNat_bmod]
  unfold Int.bmod
  dsimp only
  split <;> (try split) <;> omega

@[simp] theorem cast_i16_i32_eq (x : Int16) :
    (Hiss.cast x : Int32) = Int32.ofBitVec (x.toBitVec.signExtend 32) := by
  rw [← Int32.toBitVec_inj]
  change BitVec.ofInt 32 x.toBitVec.toInt = x.toBitVec.signExtend 32
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_signExtend_of_le (by omega)]
  have h1 := x.toBitVec.isLt
  rw [BitVec.toInt_eq_toNat_bmod]
  unfold Int.bmod
  dsimp only
  split <;> (try split) <;> omega

@[simp] theorem cast_i64_i8_eq (x : Int64) :
    (Hiss.cast x : Int8) = Int8.ofBitVec (x.toBitVec.setWidth 8) := by
  rw [← Int8.toBitVec_inj]
  change BitVec.ofInt 8 x.toBitVec.toInt = x.toBitVec.setWidth 8
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_bmod]
  have h1 := x.toBitVec.isLt
  unfold Int.bmod
  dsimp only
  split <;> omega

@[simp] theorem cast_i64_i16_eq (x : Int64) :
    (Hiss.cast x : Int16) = Int16.ofBitVec (x.toBitVec.setWidth 16) := by
  rw [← Int16.toBitVec_inj]
  change BitVec.ofInt 16 x.toBitVec.toInt = x.toBitVec.setWidth 16
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_bmod]
  have h1 := x.toBitVec.isLt
  unfold Int.bmod
  dsimp only
  split <;> omega

@[simp] theorem cast_i32_i8_eq (x : Int32) :
    (Hiss.cast x : Int8) = Int8.ofBitVec (x.toBitVec.setWidth 8) := by
  rw [← Int8.toBitVec_inj]
  change BitVec.ofInt 8 x.toBitVec.toInt = x.toBitVec.setWidth 8
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_bmod]
  have h1 := x.toBitVec.isLt
  unfold Int.bmod
  dsimp only
  split <;> omega

@[simp] theorem cast_i32_i16_eq (x : Int32) :
    (Hiss.cast x : Int16) = Int16.ofBitVec (x.toBitVec.setWidth 16) := by
  rw [← Int16.toBitVec_inj]
  change BitVec.ofInt 16 x.toBitVec.toInt = x.toBitVec.setWidth 16
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_bmod]
  have h1 := x.toBitVec.isLt
  unfold Int.bmod
  dsimp only
  split <;> omega

-- ---------------------------------------------------------------------------
-- Additional shift BitVec bridges (u8, u16, u32, u64, i32, i64)
-- ---------------------------------------------------------------------------

@[simp] theorem shl_u8_nat_eq (x : UInt8) (n : Nat) :
    Hiss.shl x n = x <<< (UInt8.ofNat (n % 8)) := by
  apply UInt8.eq_of_toBitVec_eq
  change BitVec.ofInt 8 ((x.toNat : Int) * ((2 ^ ((n : Int).emod (8 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec <<< ((UInt8.ofNat (n % 8)).toBitVec % 8)
  rw [int_emod_nat_eq, ← Int.natCast_mul, BitVec.ofInt_natCast]
  have hm : ((UInt8.ofNat (n % 8)).toBitVec % 8).toNat = n % 8 := by
    change ((n % 8) % 2 ^ 8) % 8 = n % 8
    omega
  rw [BitVec.shiftLeft_eq', hm]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

@[simp] theorem shr_u8_nat_eq (x : UInt8) (n : Nat) :
    Hiss.shr x n = x >>> (UInt8.ofNat (n % 8)) := by
  apply UInt8.eq_of_toBitVec_eq
  change BitVec.ofInt 8 (Int.fdiv (x.toNat : Int) ((2 ^ ((n : Int).emod (8 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec >>> ((UInt8.ofNat (n % 8)).toBitVec % 8)
  rw [int_emod_nat_eq, int_fdiv_nat_eq, BitVec.ofInt_natCast]
  have hm : ((UInt8.ofNat (n % 8)).toBitVec % 8).toNat = n % 8 := by
    change ((n % 8) % 2 ^ 8) % 8 = n % 8
    omega
  rw [BitVec.ushiftRight_eq', hm]
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat / 2 ^ (n % 8) < 2 ^ 8 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.toBitVec.isLt
  simp [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt]

@[simp] theorem shl_u16_nat_eq (x : UInt16) (n : Nat) :
    Hiss.shl x n = x <<< (UInt16.ofNat (n % 16)) := by
  apply UInt16.eq_of_toBitVec_eq
  change BitVec.ofInt 16 ((x.toNat : Int) * ((2 ^ ((n : Int).emod (16 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec <<< ((UInt16.ofNat (n % 16)).toBitVec % 16)
  rw [int_emod_nat_eq, ← Int.natCast_mul, BitVec.ofInt_natCast]
  have hm : ((UInt16.ofNat (n % 16)).toBitVec % 16).toNat = n % 16 := by
    change ((n % 16) % 2 ^ 16) % 16 = n % 16
    omega
  rw [BitVec.shiftLeft_eq', hm]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

@[simp] theorem shr_u16_nat_eq (x : UInt16) (n : Nat) :
    Hiss.shr x n = x >>> (UInt16.ofNat (n % 16)) := by
  apply UInt16.eq_of_toBitVec_eq
  change BitVec.ofInt 16 (Int.fdiv (x.toNat : Int) ((2 ^ ((n : Int).emod (16 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec >>> ((UInt16.ofNat (n % 16)).toBitVec % 16)
  rw [int_emod_nat_eq, int_fdiv_nat_eq, BitVec.ofInt_natCast]
  have hm : ((UInt16.ofNat (n % 16)).toBitVec % 16).toNat = n % 16 := by
    change ((n % 16) % 2 ^ 16) % 16 = n % 16
    omega
  rw [BitVec.ushiftRight_eq', hm]
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat / 2 ^ (n % 16) < 2 ^ 16 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.toBitVec.isLt
  simp [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt]

@[simp] theorem shl_u8_u8_eq (x b : UInt8) :
    Hiss.shl x b = x <<< (UInt8.ofNat (b.toNat % 8)) := by
  simpa [Hiss.shl, ShiftCount.toIntCount] using shl_u8_nat_eq x b.toNat

@[simp] theorem shr_u8_u8_eq (x b : UInt8) :
    Hiss.shr x b = x >>> (UInt8.ofNat (b.toNat % 8)) := by
  simpa [Hiss.shr, ShiftCount.toIntCount] using shr_u8_nat_eq x b.toNat

@[simp] theorem shl_u16_u16_eq (x b : UInt16) :
    Hiss.shl x b = x <<< (UInt16.ofNat (b.toNat % 16)) := by
  simpa [Hiss.shl, ShiftCount.toIntCount] using shl_u16_nat_eq x b.toNat

@[simp] theorem shr_u16_u16_eq (x b : UInt16) :
    Hiss.shr x b = x >>> (UInt16.ofNat (b.toNat % 16)) := by
  simpa [Hiss.shr, ShiftCount.toIntCount] using shr_u16_nat_eq x b.toNat

@[simp] theorem shl_u32_u32_eq (x b : UInt32) :
    Hiss.shl x b = x <<< (UInt32.ofNat (b.toNat % 32)) := by
  simpa [Hiss.shl, ShiftCount.toIntCount] using shl_u32_nat_eq x b.toNat

@[simp] theorem shl_u64_u64_eq (x b : UInt64) :
    Hiss.shl x b = x <<< (UInt64.ofNat (b.toNat % 64)) := by
  simpa [Hiss.shl, ShiftCount.toIntCount] using shl_u64_nat_eq x b.toNat

@[simp] theorem shr_u64_u64_eq (x b : UInt64) :
    Hiss.shr x b = x >>> (UInt64.ofNat (b.toNat % 64)) := by
  simpa [Hiss.shr, ShiftCount.toIntCount] using shr_u64_nat_eq x b.toNat

@[simp] theorem shr_u64_u32_eq (x : UInt64) (b : UInt32) :
    Hiss.shr x b = x >>> (UInt64.ofNat (b.toNat % 64)) := by
  simpa [Hiss.shr, ShiftCount.toIntCount] using shr_u64_nat_eq x b.toNat

private theorem bitvec_toInt_emod (w : Nat) (x : BitVec w) :
    x.toInt % ((2 ^ w : Nat) : Int) = (x.toNat : Int) := by
  have hx : x.toNat < 2 ^ w := x.isLt
  rw [BitVec.toInt_eq_toNat_bmod]
  unfold Int.bmod
  dsimp only
  have hmod : (x.toNat : Int) % ((2 ^ w : Nat) : Int) = (x.toNat : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  split
  · exact hmod
  · have hsub : (x.toNat : Int) - ((2 ^ w : Nat) : Int) =
        (x.toNat : Int) + (-1) * ((2 ^ w : Nat) : Int) := by omega
    rw [hsub, Int.add_mul_emod_self_right, hmod]

private theorem bitvec_ofInt_mul_pow2 (w : Nat) (x : BitVec w) (k : Nat) :
    BitVec.ofInt w (x.toInt * ((2 ^ k : Nat) : Int)) = x <<< k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hx_lt : x.toNat < 2 ^ w := x.isLt
  have hmod_x : (x.toNat : Int) % ((2 ^ w : Nat) : Int) = (x.toNat : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hmul : (x.toInt * ((2 ^ k : Nat) : Int)) % ((2 ^ w : Nat) : Int) =
      ((x.toNat * 2 ^ k : Nat) : Int) % ((2 ^ w : Nat) : Int) := by
    rw [Int.mul_emod, bitvec_toInt_emod, ← hmod_x, ← Int.mul_emod, ← Int.natCast_mul]
  rw [hmul]
  change (((x.toNat * 2 ^ k) % 2 ^ w : Nat) : Int).toNat = (x.toNat * 2 ^ k) % 2 ^ w
  rfl

@[simp] theorem shl_i32_nat_eq (x : Int32) (n : Nat) :
    Hiss.shl x n = Int32.ofBitVec (x.toBitVec <<< (n % 32)) := by
  rw [← Int32.toBitVec_inj]
  change BitVec.ofInt 32 (x.toInt * ((2 ^ ((n : Int).emod (32 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec <<< (n % 32)
  rw [int_emod_nat_eq]
  exact bitvec_ofInt_mul_pow2 32 x.toBitVec (n % 32)

@[simp] theorem shl_i64_nat_eq (x : Int64) (n : Nat) :
    Hiss.shl x n = Int64.ofBitVec (x.toBitVec <<< (n % 64)) := by
  rw [← Int64.toBitVec_inj]
  change BitVec.ofInt 64 (x.toInt * ((2 ^ ((n : Int).emod (64 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec <<< (n % 64)
  rw [int_emod_nat_eq]
  exact bitvec_ofInt_mul_pow2 64 x.toBitVec (n % 64)

private theorem int_fdiv_pow2_eq_ediv (a : Int) (k : Nat) :
    Int.fdiv a ((2 ^ k : Nat) : Int) = a / ((2 ^ k : Nat) : Int) :=
  Int.fdiv_eq_ediv_of_nonneg a (Int.natCast_nonneg (2 ^ k))

private theorem int_ediv_pow2_bounds (a : Int) (half k : Nat)
    (hlo : -(half : Int) ≤ a) (hhi : a < (half : Int)) :
    -(half : Int) ≤ a / ((2 ^ k : Nat) : Int) ∧ a / ((2 ^ k : Nat) : Int) < (half : Int) := by
  cases h2 : (2 ^ k : Nat) with
  | zero => have := Nat.two_pow_pos k; omega
  | succ d =>
      cases a with
      | ofNat m =>
          have hd : m / (d + 1) ≤ m := Nat.div_le_self m (d + 1)
          have heq : (Int.ofNat m) / ((d + 1 : Nat) : Int) = ((m / (d + 1) : Nat) : Int) := by
            rw [show Int.ofNat m = (m : Int) from rfl, ← Int.natCast_ediv]
          rw [heq]
          generalize hq : m / (d + 1) = q at hd ⊢
          simp only [Int.ofNat_eq_natCast] at hlo hhi
          omega
      | negSucc m =>
          have hd : m / (d + 1) ≤ m := Nat.div_le_self m (d + 1)
          have heq : Int.negSucc m / ((d + 1 : Nat) : Int) = Int.negSucc (m / (d + 1)) := rfl
          rw [heq]
          generalize hq : m / (d + 1) = q at hd ⊢
          simp only [Int.negSucc_eq] at hlo hhi ⊢
          omega

private theorem int_bmod_of_bounds (z : Int) (half : Nat)
    (hlo : -(half : Int) ≤ z) (hhi : z < (half : Int)) :
    Int.bmod z (2 * half) = z := by
  unfold Int.bmod
  dsimp only
  by_cases hz : 0 ≤ z
  · have hm : z % ((2 * half : Nat) : Int) = z := Int.emod_eq_of_lt hz (by omega)
    rw [hm]
    split <;> omega
  · have h1 : (z + 1 * ((2 * half : Nat) : Int)) % ((2 * half : Nat) : Int) =
        z % ((2 * half : Nat) : Int) :=
      Int.add_mul_emod_self_right z 1 ((2 * half : Nat) : Int)
    have h2 : (z + 1 * ((2 * half : Nat) : Int)) % ((2 * half : Nat) : Int) =
        z + 1 * ((2 * half : Nat) : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hm : z % ((2 * half : Nat) : Int) = z + ((2 * half : Nat) : Int) := by omega
    rw [hm]
    split <;> omega

@[simp] theorem shr_i32_nat_eq (x : Int32) (n : Nat) :
    Hiss.shr x n = Int32.ofBitVec (x.toBitVec.sshiftRight (n % 32)) := by
  rw [← Int32.toBitVec_inj]
  change BitVec.ofInt 32 (Int.fdiv x.toInt ((2 ^ ((n : Int).emod (32 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec.sshiftRight (n % 32)
  rw [int_emod_nat_eq, int_fdiv_pow2_eq_ediv]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt]
  have hlt : x.toBitVec.toInt < ((2 ^ 31 : Nat) : Int) := by
    have := BitVec.toInt_lt (x := x.toBitVec)
    omega
  have hge := x.toBitVec.isLt
  have hlo : -((2 ^ 31 : Nat) : Int) ≤ x.toBitVec.toInt := by
    rw [BitVec.toInt_eq_toNat_bmod]; unfold Int.bmod; dsimp only; split <;> omega
  obtain ⟨hq_lo, hq_hi⟩ := int_ediv_pow2_bounds x.toBitVec.toInt (2 ^ 31) (n % 32) hlo hlt
  have hshift : x.toBitVec.toInt >>> (n % 32) = x.toBitVec.toInt / ((2 ^ (n % 32) : Nat) : Int) :=
    Int.shiftRight_eq_div_pow x.toBitVec.toInt (n % 32)
  rw [Int32.toInt, hshift]
  exact int_bmod_of_bounds (x.toBitVec.toInt / ((2 ^ (n % 32) : Nat) : Int)) (2 ^ 31) hq_lo hq_hi

@[simp] theorem shr_i64_nat_eq (x : Int64) (n : Nat) :
    Hiss.shr x n = Int64.ofBitVec (x.toBitVec.sshiftRight (n % 64)) := by
  rw [← Int64.toBitVec_inj]
  change BitVec.ofInt 64 (Int.fdiv x.toInt ((2 ^ ((n : Int).emod (64 : Nat)).toNat : Nat) : Int)) =
    x.toBitVec.sshiftRight (n % 64)
  rw [int_emod_nat_eq, int_fdiv_pow2_eq_ediv]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt]
  have hlt : x.toBitVec.toInt < ((2 ^ 63 : Nat) : Int) := by
    have := BitVec.toInt_lt (x := x.toBitVec)
    omega
  have hge := x.toBitVec.isLt
  have hlo : -((2 ^ 63 : Nat) : Int) ≤ x.toBitVec.toInt := by
    rw [BitVec.toInt_eq_toNat_bmod]; unfold Int.bmod; dsimp only; split <;> omega
  obtain ⟨hq_lo, hq_hi⟩ := int_ediv_pow2_bounds x.toBitVec.toInt (2 ^ 63) (n % 64) hlo hlt
  have hshift : x.toBitVec.toInt >>> (n % 64) = x.toBitVec.toInt / ((2 ^ (n % 64) : Nat) : Int) :=
    Int.shiftRight_eq_div_pow x.toBitVec.toInt (n % 64)
  rw [Int64.toInt, hshift]
  exact int_bmod_of_bounds (x.toBitVec.toInt / ((2 ^ (n % 64) : Nat) : Int)) (2 ^ 63) hq_lo hq_hi

-- ---------------------------------------------------------------------------
-- Array / slice / resizeShrink / CapArray / read_u64le algebra
-- ---------------------------------------------------------------------------

@[simp] theorem len_push {α : Type} (a : Array α) (v : α) :
    Hiss.len (a.push v) = Int64.ofNat (a.size + 1) := by
  simp [Hiss.len]

@[simp] theorem len_append {α : Type} (a b : Array α) :
    Hiss.len (a ++ b) = Int64.ofNat (a.size + b.size) := by
  simp [Hiss.len]

@[simp] theorem len_extract {α : Type} (a : Array α) (start stop : Nat) :
    Hiss.len (a.extract start stop) = Int64.ofNat (Nat.min stop a.size - start) := by
  simp [Hiss.len]

@[simp] theorem len_set {α : Type} (a : Array α) (i : Nat) (v : α) (h : i < a.size) :
    Hiss.len (a.set i v h) = Hiss.len a := by
  simp [Hiss.len]

theorem get_push_lt {α : Type} (a : Array α) (v : α) (i : Int64)
    (h1 : 0 ≤ i.toInt) (h2 : i.toInt.toNat < a.size) :
    Hiss.get (a.push v) i = .ok a[i.toInt.toNat] := by
  rw [Hiss.get_of_bounds (a.push v) i h1 (by rw [Array.size_push]; omega)]
  exact congrArg Except.ok (Array.getElem_push_lt h2)

theorem get_push_last {α : Type} (a : Array α) (v : α) (hsz : a.size < 2 ^ 63) :
    Hiss.get (a.push v) (Hiss.len a) = .ok v := by
  have hl : (Hiss.len a).toInt = (a.size : Int) := int64_len_toInt a hsz
  have hidx : (Hiss.len a).toInt.toNat = a.size := by omega
  rw [Hiss.get_of_bounds (a.push v) (Hiss.len a) (by omega) (by rw [Array.size_push]; omega)]
  simp only [hidx, Array.getElem_push_eq]

theorem get_append_left {α : Type} (a b : Array α) (i : Int64)
    (h1 : 0 ≤ i.toInt) (h2 : i.toInt.toNat < a.size) :
    Hiss.get (a ++ b) i = .ok a[i.toInt.toNat] := by
  rw [Hiss.get_of_bounds (a ++ b) i h1 (by rw [Array.size_append]; omega)]
  exact congrArg Except.ok (Array.getElem_append_left h2)

theorem get_append_right {α : Type} (a b : Array α) (i : Int64)
    (h1 : 0 ≤ i.toInt) (h2 : a.size ≤ i.toInt.toNat) (h3 : i.toInt.toNat < a.size + b.size) :
    Hiss.get (a ++ b) i = .ok (b[i.toInt.toNat - a.size]'(by omega)) := by
  rw [Hiss.get_of_bounds (a ++ b) i h1 (by rw [Array.size_append]; omega)]
  exact congrArg Except.ok (Array.getElem_append_right h2)

theorem get_extract {α : Type} (a : Array α) (start stop : Nat) (i : Int64)
    (h1 : 0 ≤ i.toInt) (h2 : i.toInt.toNat < Nat.min stop a.size - start) :
    Hiss.get (a.extract start stop) i = .ok (a[start + i.toInt.toNat]'(
      Nat.lt_of_lt_of_le (Nat.add_comm i.toInt.toNat start ▸ Nat.lt_sub_iff_add_lt.mp h2)
        (Nat.min_le_right stop a.size))) := by
  rw [Hiss.get_of_bounds (a.extract start stop) i h1 (by rw [Array.size_extract]; omega)]
  simp only [Array.getElem_extract]

theorem slice_zero_len {α : Type} (a : Array α) (hsz : a.size < 2 ^ 63) :
    Hiss.slice a 0 (Hiss.len a) = .ok a := by
  have hl : (Hiss.len a).toInt = (a.size : Int) := int64_len_toInt a hsz
  have h0 : (0 : Int64).toInt = 0 := by decide
  rw [Hiss.slice_of_bounds a 0 (Hiss.len a) (by omega) (by omega) (by omega)]
  have : (0 : Int64).toInt.toNat = 0 := by omega
  have : (Hiss.len a).toInt.toNat = a.size := by omega
  simp [*]

theorem slice_drop_eq {α : Type} (a : Array α) (lo : Int64)
    (h1 : 0 ≤ lo.toInt) (h2 : lo.toInt ≤ (a.size : Int)) (h3 : a.size < 2 ^ 63) :
    Hiss.slice a lo (Hiss.len a) = .ok (a.extract lo.toInt.toNat a.size) := by
  have hl : (Hiss.len a).toInt = (a.size : Int) := int64_len_toInt a h3
  rw [Hiss.slice_of_bounds a lo (Hiss.len a) h1 (by omega) (by omega)]
  have : (Hiss.len a).toInt.toNat = a.size := by omega
  simp [*]

/-- A view made where a slice is taken covers the slice's elements there
(`docs/goose_spec.md` §3.10). -/
theorem view_of {α : Type} (a : Array α) (lo hi : Int64) :
    (Hiss.view a lo hi).map (·.of a) = Hiss.slice a lo hi := by
  unfold Hiss.view Hiss.slice
  by_cases h : 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt.toNat ≤ a.size
  · rw [if_pos h, dif_pos h.1, dif_pos h.2.1, dif_pos h.2.2]
    rfl
  · rw [if_neg h]
    by_cases h1 : 0 ≤ lo.toInt
    · rw [dif_pos h1]
      by_cases h2 : lo.toInt ≤ hi.toInt
      · rw [dif_pos h2, dif_neg (fun h3 => h ⟨h1, h2, h3⟩)]
        rfl
      · rw [dif_neg h2]
        rfl
    · rw [dif_neg h1]
      rfl

/-- A whole array viewed as a slice is all of it (`docs/goose_spec.md` §3.10). -/
@[simp] theorem View.whole_of {α : Type} (a : Array α) : (View.whole a).of a = a := by
  simp [View.whole, View.of]

/-- A slice of a view covers the slice of its elements, while the array still
holds them (`docs/goose_spec.md` §3.10, §5.1). -/
theorem View.sub_of {α : Type} (v : View) (a : Array α) (lo hi : Int64)
    (hv : v.lo ≤ v.hi) (h : v.hi ≤ a.size) :
    (v.sub a lo hi).map (·.of a) = Hiss.slice (v.of a) lo hi := by
  unfold View.sub Hiss.slice
  by_cases hc : 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt.toNat ≤ (v.of a).size
  · rw [if_pos hc, dif_pos hc.1, dif_pos hc.2.1, dif_pos hc.2.2]
    have h3 := hc.2.2
    simp only [View.of, Array.size_extract] at h3
    show Except.ok (a.extract (v.lo + lo.toInt.toNat) (v.lo + hi.toInt.toNat))
      = Except.ok ((a.extract v.lo v.hi).extract lo.toInt.toNat hi.toInt.toNat)
    rw [Array.extract_extract]
    rw [Nat.min_eq_left h] at h3
    rw [Nat.min_eq_left (by omega : v.lo + hi.toInt.toNat ≤ v.hi)]
  · rw [if_neg hc]
    by_cases h1 : 0 ≤ lo.toInt
    · rw [dif_pos h1]
      by_cases h2 : lo.toInt ≤ hi.toInt
      · rw [dif_pos h2, dif_neg (fun h3 => hc ⟨h1, h2, h3⟩)]
        rfl
      · rw [dif_neg h2]
        rfl
    · rw [dif_neg h1]
      rfl

@[simp] theorem resizeShrink_neg {α : Type} (a : Array α) (n : Int64) (h : n.toInt < 0) :
    Hiss.resizeShrink a n = .error .outOfBounds := by
  unfold Hiss.resizeShrink
  have hn : ¬ (0 ≤ n.toInt) := by omega
  simp [hn]

@[simp] theorem resizeShrink_gt {α : Type} (a : Array α) (n : Int64)
    (h1 : 0 ≤ n.toInt) (h2 : a.size < n.toInt.toNat) :
    Hiss.resizeShrink a n = .error .outOfBounds := by
  unfold Hiss.resizeShrink
  rw [dite_eq_left h1, dite_eq_right (by omega)]

@[simp] theorem resizeShrink_le {α : Type} (a : Array α) (n : Int64)
    (h1 : 0 ≤ n.toInt) (h2 : n.toInt.toNat ≤ a.size) :
    Hiss.resizeShrink a n = .ok (a.extract 0 n.toInt.toNat) := by
  unfold Hiss.resizeShrink
  rw [dite_eq_left h1, dite_eq_left h2]

theorem resizeShrink_self_len {α : Type} (a : Array α) (hsz : a.size < 2 ^ 63) :
    Hiss.resizeShrink a (Hiss.len a) = .ok a := by
  have hl : (Hiss.len a).toInt = (a.size : Int) := int64_len_toInt a hsz
  rw [Hiss.resizeShrink_le a (Hiss.len a) (by omega) (by omega)]
  have : (Hiss.len a).toInt.toNat = a.size := by omega
  simp [*]

theorem resizeShrink_append_prefix {α : Type} (a b : Array α) (hsz : a.size < 2 ^ 63) :
    Hiss.resizeShrink (a ++ b) (Hiss.len a) = .ok a := by
  have hl : (Hiss.len a).toInt = (a.size : Int) := int64_len_toInt a hsz
  have hidx : (Hiss.len a).toInt.toNat = a.size := by omega
  rw [Hiss.resizeShrink_le (a ++ b) (Hiss.len a) (by omega) (by rw [Array.size_append]; omega)]
  apply congrArg Except.ok
  apply Array.ext
  · simp only [Array.size_extract, Array.size_append, hidx]; omega
  · intro j hj1 hj2
    simp only [Array.getElem_extract, Nat.zero_add, Array.getElem_append_left hj2]

@[simp] theorem resizeFill_neg {α : Type} (a : Array α) (n : Int64) (v : α) (h : n.toInt < 0) :
    Hiss.resizeFill a n v = .error .outOfBounds := by
  unfold Hiss.resizeFill
  have hn : ¬ (0 ≤ n.toInt) := by omega
  simp [hn]

@[simp] theorem resizeFill_le {α : Type} (a : Array α) (n : Int64) (v : α)
    (h1 : 0 ≤ n.toInt) (h2 : n.toInt.toNat ≤ a.size) :
    Hiss.resizeFill a n v = .ok (a.extract 0 n.toInt.toNat) := by
  unfold Hiss.resizeFill
  rw [dite_eq_left h1, dite_eq_left h2]

@[simp] theorem resizeFill_gt {α : Type} (a : Array α) (n : Int64) (v : α)
    (h1 : 0 ≤ n.toInt) (h2 : a.size < n.toInt.toNat) :
    Hiss.resizeFill a n v = .ok (a ++ Array.replicate (n.toInt.toNat - a.size) v) := by
  unfold Hiss.resizeFill
  rw [dite_eq_left h1, dite_eq_right (by omega)]

@[simp] theorem popN_neg {α : Type} (a : Array α) (n : Int64) (h : n.toInt < 0) :
    Hiss.popN a n = .error .outOfBounds := by
  unfold Hiss.popN
  have hn : ¬ (0 ≤ n.toInt) := by omega
  simp [hn]

@[simp] theorem popN_gt {α : Type} (a : Array α) (n : Int64)
    (h1 : 0 ≤ n.toInt) (h2 : a.size < n.toInt.toNat) :
    Hiss.popN a n = .error .outOfBounds := by
  unfold Hiss.popN
  rw [dite_eq_left h1, dite_eq_right (by omega)]

@[simp] theorem popN_le {α : Type} (a : Array α) (n : Int64)
    (h1 : 0 ≤ n.toInt) (h2 : n.toInt.toNat ≤ a.size) :
    Hiss.popN a n = .ok (a.extract 0 (a.size - n.toInt.toNat)) := by
  unfold Hiss.popN
  rw [dite_eq_left h1, dite_eq_left h2]

theorem pushCap_ok {α : Type} {cap : Nat} (a : CapArray α cap) (v : α) (h : a.data.size < cap) :
    Hiss.pushCap a v = .ok ⟨a.data.push v⟩ := by
  simp [Hiss.pushCap, h]

theorem pushCap_full {α : Type} {cap : Nat} (a : CapArray α cap) (v : α) (h : cap ≤ a.data.size) :
    Hiss.pushCap a v = .error .outOfBounds := by
  simp [Hiss.pushCap, Nat.not_lt.mpr h]

theorem pushCap_size_le {α : Type} {cap : Nat} {a a' : CapArray α cap} {v : α}
    (h : Hiss.pushCap a v = .ok a') : a'.data.size ≤ cap := by
  unfold Hiss.pushCap at h
  split at h
  · cases h; simp; omega
  · cases h

theorem appendCap_ok {α : Type} {cap : Nat} (a : CapArray α cap) (xs : Array α)
    (h : a.data.size + xs.size ≤ cap) :
    Hiss.appendCap a xs = .ok ⟨a.data ++ xs⟩ := by
  simp [Hiss.appendCap, h]

theorem appendCap_full {α : Type} {cap : Nat} (a : CapArray α cap) (xs : Array α)
    (h : cap < a.data.size + xs.size) :
    Hiss.appendCap a xs = .error .outOfBounds := by
  simp [Hiss.appendCap, Nat.not_le.mpr h]

theorem appendCap_size_le {α : Type} {cap : Nat} {a a' : CapArray α cap} {xs : Array α}
    (h : Hiss.appendCap a xs = .ok a') : a'.data.size ≤ cap := by
  unfold Hiss.appendCap at h
  split at h
  · cases h; simp; omega
  · cases h

theorem resizeCap_size_le {α : Type} {cap : Nat} {a a' : CapArray α cap} {n : Int64} {v : α}
    (h : Hiss.resizeCap a n v = .ok a') : a'.data.size ≤ cap := by
  unfold Hiss.resizeCap at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · cases h; simp only [Array.size_extract]; omega
      · cases h; simp only [Array.size_append, Array.size_replicate]; omega
    · cases h
  · cases h

theorem read_u64le_bounds (src : Array UInt8) (pos : Int64)
    (hlo : 0 ≤ pos.toInt) (hhi : pos.toInt.toNat + 8 ≤ src.size) :
    let p := pos.toInt.toNat
    let b (k : Nat) (hk : k < 8) : UInt64 := (src[p + k]'(by omega)).toUInt64
    Hiss.read_u64le src pos =
      (b 0 (by decide) ||| (b 1 (by decide) <<< 8) ||| (b 2 (by decide) <<< 16)
       ||| (b 3 (by decide) <<< 24) ||| (b 4 (by decide) <<< 32)
       ||| (b 5 (by decide) <<< 40) ||| (b 6 (by decide) <<< 48)
       ||| (b 7 (by decide) <<< 56), true) := by
  unfold Hiss.read_u64le
  rw [dite_eq_left hlo, dite_eq_left hhi]

theorem read_u64le_short (src : Array UInt8) (pos : Int64)
    (h : pos.toInt < 0 ∨ src.size < pos.toInt.toNat + 8) :
    Hiss.read_u64le src pos = (0, false) := by
  unfold Hiss.read_u64le
  rcases h with hneg | hshort
  · rw [dite_eq_right (by omega)]
  · by_cases hlo : 0 ≤ pos.toInt
    · rw [dite_eq_left hlo, dite_eq_right (by omega)]
    · rw [dite_eq_right hlo]

-- ---------------------------------------------------------------------------
-- Loop invariant combinators (for emitted `for _h in [0 : n]` and `for x in xs`)
-- ---------------------------------------------------------------------------

theorem rangeCount_eq_sub {lo hi : Int64} (h : lo.toInt ≤ hi.toInt) :
    Hiss.rangeCount lo hi = (hi.toInt - lo.toInt).toNat := by
  unfold Hiss.rangeCount
  by_cases heq : hi.toInt ≤ lo.toInt
  · rw [ite_eq_left heq]; omega
  · rw [ite_eq_right heq]

private theorem forIn_list_inv {α σ : Type} (l : List α) (init : σ) (P : Nat → σ → Prop)
    (f : α → σ → Id (ForInStep σ))
    (h0 : P 0 init)
    (hstep : ∀ i (hi : i < l.length) s, P i s →
      ∃ s', (f l[i] s).run = .yield s' ∧ P (i + 1) s') :
    P l.length (ForIn.forIn (m := Id) l init f).run := by
  suffices ∀ (xs : List α) (offset : Nat) (s : σ), P offset s →
      (∀ i (hi : i < xs.length) t, P (offset + i) t →
        ∃ t', (f xs[i] t).run = .yield t' ∧ P (offset + i + 1) t') →
      P (offset + xs.length) (ForIn.forIn (m := Id) xs s f).run by
    simpa using this l 0 init h0 (by simpa using hstep)
  intro xs
  induction xs with
  | nil =>
      intro offset s hs _
      simp only [List.forIn_nil, List.length_nil, Nat.add_zero, id_run_pure]
      exact hs
  | cons a as ih =>
      intro offset s hs hst
      obtain ⟨s', hf, hs'⟩ := hst 0 (by simp) s (by simpa using hs)
      simp only [List.getElem_cons_zero] at hf
      have hstep_tail : ∀ i (hi : i < as.length) t, P (offset + 1 + i) t →
          ∃ t', (f as[i] t).run = .yield t' ∧ P (offset + 1 + i + 1) t' := by
        intro i hi t ht
        have := hst (i + 1) (by simp; omega) t (by simpa [Nat.add_assoc, Nat.add_comm 1] using ht)
        simpa [Nat.add_assoc, Nat.add_comm 1] using this
      have htail := ih (offset + 1) s' hs' hstep_tail
      have hres : (ForIn.forIn (m := Id) (a :: as) s f).run =
          (ForIn.forIn (m := Id) as s' f).run := by
        have hf' : f a s = .yield s' := hf
        simp [List.forIn_cons, hf', bind, Id.run]
      rw [hres]
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using htail

private theorem forIn_list_res_inv {α σ : Type} (l : List α) (init : σ) (P : Nat → σ → Prop)
    (f : α → σ → Res (ForInStep σ))
    (h0 : P 0 init)
    (hstep : ∀ i (hi : i < l.length) s, P i s →
      ∃ s', f l[i] s = .ok (.yield s') ∧ P (i + 1) s') :
    ∃ out, ForIn.forIn (m := Res) l init f = .ok out ∧ P l.length out := by
  suffices ∀ (xs : List α) (offset : Nat) (s : σ), P offset s →
      (∀ i (hi : i < xs.length) t, P (offset + i) t →
        ∃ t', f xs[i] t = .ok (.yield t') ∧ P (offset + i + 1) t') →
      ∃ out, ForIn.forIn (m := Res) xs s f = .ok out ∧ P (offset + xs.length) out by
    simpa using this l 0 init h0 (by simpa using hstep)
  intro xs
  induction xs with
  | nil =>
      intro offset s hs _
      exact ⟨s, by simp [List.forIn_nil, pure, Except.pure], by simpa using hs⟩
  | cons a as ih =>
      intro offset s hs hst
      obtain ⟨s', hf, hs'⟩ := hst 0 (by simp) s (by simpa using hs)
      simp only [List.getElem_cons_zero] at hf
      have hstep_tail : ∀ i (hi : i < as.length) t, P (offset + 1 + i) t →
          ∃ t', f as[i] t = .ok (.yield t') ∧ P (offset + 1 + i + 1) t' := by
        intro i hi t ht
        have := hst (i + 1) (by simp; omega) t (by simpa [Nat.add_assoc, Nat.add_comm 1] using ht)
        simpa [Nat.add_assoc, Nat.add_comm 1] using this
      obtain ⟨out, hrest, hout⟩ := ih (offset + 1) s' hs' hstep_tail
      refine ⟨out, ?_, by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hout⟩
      simp [List.forIn_cons, hf, bind, Except.bind, hrest]

theorem forIn_range_inv {σ : Type} (n : Nat) (init : σ) (P : Nat → σ → Prop)
    (f : Nat → σ → Id (ForInStep σ))
    (h0 : P 0 init)
    (hstep : ∀ i s, i < n → P i s →
      ∃ s', (f i s).run = .yield s' ∧ P (i + 1) s') :
    P n (ForIn.forIn (m := Id) [0 : n] init f).run := by
  have hlen : (List.range' 0 n 1).length = n := List.length_range'
  have hr : (ForIn.forIn (m := Id) [0 : n] init f).run =
      (ForIn.forIn (m := Id) (List.range' 0 n 1) init f).run := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [hr]
  have h := forIn_list_inv (List.range' 0 n 1) init P f h0 (by
    intro i hi s hs
    have hi' : i < n := by omega
    have hget : (List.range' 0 n 1)[i] = i := by simp [List.getElem_range']
    rw [hget]
    exact hstep i s hi' hs)
  rwa [hlen] at h

theorem forIn_range_res_inv {σ : Type} (n : Nat) (init : σ) (P : Nat → σ → Prop)
    (f : Nat → σ → Res (ForInStep σ))
    (h0 : P 0 init)
    (hstep : ∀ i s, i < n → P i s →
      ∃ s', f i s = .ok (.yield s') ∧ P (i + 1) s') :
    ∃ out, ForIn.forIn (m := Res) [0 : n] init f = .ok out ∧ P n out := by
  have hlen : (List.range' 0 n 1).length = n := List.length_range'
  have hr : ForIn.forIn (m := Res) [0 : n] init f =
      ForIn.forIn (m := Res) (List.range' 0 n 1) init f := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [hr]
  have h := forIn_list_res_inv (List.range' 0 n 1) init P f h0 (by
    intro i hi s hs
    have hi' : i < n := by omega
    have hget : (List.range' 0 n 1)[i] = i := by simp [List.getElem_range']
    rw [hget]
    exact hstep i s hi' hs)
  rwa [hlen] at h

theorem forIn_array_inv {α σ : Type} (xs : Array α) (init : σ) (P : Nat → σ → Prop)
    (f : α → σ → Id (ForInStep σ))
    (h0 : P 0 init)
    (hstep : ∀ i (hi : i < xs.size) s, P i s →
      ∃ s', (f xs[i] s).run = .yield s' ∧ P (i + 1) s') :
    P xs.size (ForIn.forIn (m := Id) xs init f).run := by
  rw [← Array.forIn_toList, ← Array.length_toList]
  exact forIn_list_inv xs.toList init P f h0 (by
    intro i hi s hs
    exact hstep i (by simpa [Array.length_toList] using hi) s hs)

theorem forIn_array_res_inv {α σ : Type} (xs : Array α) (init : σ) (P : Nat → σ → Prop)
    (f : α → σ → Res (ForInStep σ))
    (h0 : P 0 init)
    (hstep : ∀ i (hi : i < xs.size) s, P i s →
      ∃ s', f xs[i] s = Except.ok (.yield s') ∧ P (i + 1) s') :
    ∃ out, ForIn.forIn (m := Res) xs init f = Except.ok out ∧ P xs.size out := by
  rw [← Array.forIn_toList, ← Array.length_toList]
  exact forIn_list_res_inv xs.toList init P f h0 (by
    intro i hi s hs
    exact hstep i (by simpa [Array.length_toList] using hi) s hs)

-- ---------------------------------------------------------------------------
-- Terminating loops and recursion: the trip counts and measures of counted
-- `while` loops and decreasing recursive functions, and their termination
-- proofs
-- ---------------------------------------------------------------------------

/-- The trips of a counter that goes from `lo` up to `hi`, or from `hi` down to `lo`, one at a
time: `hi - lo` as a natural, `0` when `hi ≤ lo` (`docs/goose_spec.md` §6.2, §6.4). The trip count
of a counted `while` loop written as a `for` over a range, and the measure of one written as a
recursion, or of a recursive function that counts an argument down (§7.8). -/
def trips {α : Type} [GooseInt α] (lo hi : α) : Nat :=
  (GooseInt.toInt hi - GooseInt.toInt lo).toNat

/-- The bits of a Goose integer read as an unsigned number (`docs/goose_spec.md` §3.1, §6.2): the
measure of a recursive function (§7.8) whose argument goes down by one to zero, through the wrap
for a negative signed one, or is replaced by a remainder by it. -/
def bits {α : Type} [GooseInt α] (x : α) : Nat :=
  (GooseInt.toInt x % (2 ^ GooseInt.width α : Nat)).toNat

@[simp] theorem trips_eq_rangeCount (lo hi : Int64) : trips lo hi = rangeCount lo hi := by
  simp only [trips, rangeCount, goose_int_toInt_i64]
  split <;> omega

@[simp] theorem trips_u64 (lo hi : UInt64) : trips lo hi = hi.toNat - lo.toNat := by
  simp only [trips, goose_int_toInt_u64]
  omega

/-- What the termination proofs of hiss's loops and recursive functions need of a Goose integer
type (`docs/goose_spec.md` §3.1, §6.2): a step by one that the bound it was compared with keeps
from wrapping lowers the trips left, a step down by one from a value other than zero lowers its
bits, and so does a remainder by it (§6.2: `a % b` lies in `[0, |b|)`). -/
class Step (α : Type) [GooseInt α] [LT α] [Add α] [Sub α] [OfNat α 0] [OfNat α 1] : Prop where
  up {i n : α} : i < n → trips (i + 1) n < trips i n
  down {lo i : α} : lo < i → trips lo (i - 1) < trips lo i
  toBits {x : α} : x ≠ 0 → bits (x - 1) < bits x
  emodBits {a b r : α} : emod a b = .ok r → bits r < bits b

/-- The `Step` instance of the signed type `T` of width `w`, whose `toInt` wraps by `Int.bmod`. -/
local macro "signed_step" T:ident w:num : command => do
  let l (s : String) := Lean.mkIdent (T.getId ++ Lean.Name.mkSimple s)
  `(instance : Step $T where
      up {i n} h := by
        simp only [trips, GooseInt.toInt]
        have := $(l "lt_iff_toInt_lt").mp h
        have := $(l "le_toInt") i
        have := $(l "toInt_lt") n
        have e := $(l "toInt_add") i 1
        have := $(l "toInt_one")
        rw [Int.bmod_def] at e
        split at e <;> omega
      down {lo i} h := by
        simp only [trips, GooseInt.toInt]
        have := $(l "lt_iff_toInt_lt").mp h
        have := $(l "le_toInt") lo
        have := $(l "toInt_lt") i
        have e := $(l "toInt_sub") i 1
        have := $(l "toInt_one")
        rw [Int.bmod_def] at e
        split at e <;> omega
      toBits {x} h := by
        simp only [bits, GooseInt.toInt, GooseInt.width]
        have z := $(l "toInt_zero")
        have : x.toInt ≠ 0 := fun e => h ($(l "toInt_inj").mp (e.trans z.symm))
        have := $(l "le_toInt") x
        have := $(l "toInt_lt") x
        have e := $(l "toInt_sub") x 1
        have := $(l "toInt_one")
        rw [Int.bmod_def] at e
        split at e <;> omega
      emodBits {a b r} h := by
        unfold emod at h
        simp only [GooseInt.toInt] at h
        split at h
        · cases h
        · rename_i hb
          simp only [Except.ok.injEq] at h
          subst h
          have hb' : b.toInt ≠ 0 := by simpa using hb
          have := $(l "le_toInt") b
          have := $(l "toInt_lt") b
          have := Int.emod_nonneg a.toInt hb'
          have := Int.emod_lt a.toInt hb'
          have e := $(l "toInt_ofBitVec") (BitVec.ofInt $w (a.toInt.emod b.toInt))
          rw [BitVec.toInt_ofInt] at e
          simp only [bits, GooseInt.toInt, GooseInt.width, GooseInt.ofIntWrap, e, Int.bmod_emod]
          show ((a.toInt % b.toInt) % ((2 ^ $w : Nat) : Int)).toNat < (b.toInt % ((2 ^ $w : Nat) : Int)).toNat
          omega)

/-- The `Step` instance of the unsigned type `T` of width `w`, whose `toNat` wraps by `%`. -/
local macro "unsigned_step" T:ident w:num : command => do
  let l (s : String) := Lean.mkIdent (T.getId ++ Lean.Name.mkSimple s)
  `(instance : Step $T where
      up {i n} h := by
        simp only [trips, GooseInt.toInt]
        have := $(l "lt_iff_toNat_lt").mp h
        have := $(l "toNat_lt_size") n
        have := $(l "toNat_add") i 1
        have := $(l "toNat_one")
        have : $(l "size") = 2 ^ $w := rfl
        omega
      down {lo i} h := by
        simp only [trips, GooseInt.toInt]
        have := $(l "lt_iff_toNat_lt").mp h
        have := $(l "toNat_one")
        have := $(l "toNat_sub_of_le") i 1 ($(l "le_iff_toNat_le").mpr (by omega))
        omega
      toBits {x} h := by
        simp only [bits, GooseInt.toInt, GooseInt.width]
        have z := $(l "toNat_zero")
        have : x.toNat ≠ 0 := fun e => h ($(l "toNat_inj").mp (e.trans z.symm))
        have := $(l "toNat_lt_size") x
        have := $(l "toNat_one")
        have := $(l "toNat_sub_of_le") x 1 ($(l "le_iff_toNat_le").mpr (by omega))
        have : $(l "size") = 2 ^ $w := rfl
        omega
      emodBits {a b r} h := by
        unfold emod at h
        simp only [GooseInt.toInt] at h
        split at h
        · cases h
        · rename_i hb
          simp only [Except.ok.injEq] at h
          subst h
          have hb' : (b.toNat : Int) ≠ 0 := by simpa using hb
          have := $(l "toNat_lt_size") b
          have := Int.emod_nonneg (a.toNat : Int) hb'
          have := Int.emod_lt (a.toNat : Int) hb'
          have : $(l "size") = 2 ^ $w := rfl
          have e := $(l "toNat_ofBitVec") (a := BitVec.ofInt $w ((a.toNat : Int) % (b.toNat : Int)))
          rw [BitVec.toNat_ofInt] at e
          have m : (a.toNat : Int).emod (b.toNat : Int) = (a.toNat : Int) % (b.toNat : Int) := rfl
          simp only [bits, GooseInt.toInt, GooseInt.width, GooseInt.ofIntWrap, m]
          rw [e]
          omega)

signed_step Int8 8
signed_step Int16 16
signed_step Int32 32
signed_step Int64 64
unsigned_step UInt8 8
unsigned_step UInt16 16
unsigned_step UInt32 32
unsigned_step UInt64 64

/-- `x >>= f`, `f` given the proof that `x` gave the value (`docs/goose_spec.md` §6.2: an
operation either aborts or gives a value): the bind of `Res` as the termination proofs of hiss's
recursive definitions read it, so that the value a recursive call is given is known to be what the
operation before it gave (`Hiss.emod a b = .ok r`). -/
@[inline] def bindOk {ε α β : Type} :
    (x : Except ε α) → ((a : α) → x = .ok a → Except ε β) → Except ε β
  | .ok a, f => f a rfl
  | .error e, _ => .error e

/-- Before Lean builds a definition by well-founded recursion, each bind of `Res` becomes
`bindOk`, which puts what each operation gave into the termination proof's context; the
definition's equations keep the bind. Scoped: the modules hiss writes open `Hiss`. -/
@[scoped wf_preprocess] theorem bind_eq_bindOk {ε α β : Type} {x : Except ε α}
    {f : α → Except ε β} :
    x >>= f = bindOk x (fun a h => binderNameHint a f <| binderNameHint h () <| f a) := by
  cases x <;> rfl

/-- Proves `a < b`, `a ≤ b`, `a ≠ 0` and the like for Goose integers from the conditions in
context, by their `toInt` and `toNat` (`docs/goose_spec.md` §3.1, §6.1): the guard a decreasing
call is under, as hiss wrote it (`¬(n ≤ 0)`, `¬(n == 0) = true`, `(n != 0) = true`). -/
macro "hiss_compare" : tactic => `(tactic| (
  simp (config := { zetaDelta := true }) only [Int8.lt_iff_toInt_lt, Int16.lt_iff_toInt_lt, Int32.lt_iff_toInt_lt,
    Int64.lt_iff_toInt_lt, Int8.le_iff_toInt_le, Int16.le_iff_toInt_le, Int32.le_iff_toInt_le,
    Int64.le_iff_toInt_le, UInt8.lt_iff_toNat_lt, UInt16.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt,
    UInt64.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt16.le_iff_toNat_le, UInt32.le_iff_toNat_le,
    UInt64.le_iff_toNat_le, ← Int8.toInt_inj, ← Int16.toInt_inj, ← Int32.toInt_inj,
    ← Int64.toInt_inj, ← UInt8.toNat_inj, ← UInt16.toNat_inj, ← UInt32.toNat_inj,
    ← UInt64.toNat_inj, ne_eq, beq_iff_eq, bne_iff_ne, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true, Bool.not_eq_false,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_not,
    Decidable.not_not, GT.gt, GE.ge, Int8.toInt_ofNat, Int16.toInt_ofNat, Int32.toInt_ofNat,
    Int64.toInt_ofNat, Int8.toInt_neg, Int16.toInt_neg, Int32.toInt_neg, Int64.toInt_neg,
    Int8.size, Int16.size, Int32.size, Int64.size, Int.reduceBmod, Int.reduceNeg,
    Int.reduceNatCast, Int.cast_ofNat_Int, Nat.reducePow, Int.reducePow, UInt8.toNat_ofNat, UInt16.toNat_ofNat,
    UInt32.toNat_ofNat, UInt64.toNat_ofNat] at *
  omega))

/-- The termination proof of a step up by one against a bound: `trips (i + 1) n < trips i n`
under `i < n`, or a guard that implies it (`docs/goose_spec.md` §6.4, §7.8). -/
macro "hiss_up" : tactic => `(tactic| exact Hiss.Step.up (by hiss_compare))

/-- The termination proof of a step down by one against a bound: `trips lo (i - 1) < trips lo i`
under `lo < i`, or a guard that implies it (`docs/goose_spec.md` §6.4, §7.8). -/
macro "hiss_down" : tactic => `(tactic| exact Hiss.Step.down (by hiss_compare))

/-- The termination proof of a step down by one toward zero: `bits (n - 1) < bits n` under a
guard that `n` is not zero (`docs/goose_spec.md` §6.2, §7.8). -/
macro "hiss_to_zero" : tactic => `(tactic| exact Hiss.Step.toBits (by hiss_compare))

/-- The termination proof of a remainder by the measure: `bits r < bits b` where `Hiss.emod a b`
gave `r` (`docs/goose_spec.md` §6.2, §7.8). -/
macro "hiss_remainder" : tactic => `(tactic| exact Hiss.Step.emodBits (by assumption))

end Hiss
