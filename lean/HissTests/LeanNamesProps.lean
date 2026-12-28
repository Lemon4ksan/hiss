-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Names Lean reserves, used as Goose names in `HissTests.Gen.LeanNames`.
import Lean
import HissTests.Gen.LeanNames

namespace HissTests.LeanNamesProps

/-- Goose's keywords (goose v2026.6, docs/reference.md Appendix A): never a Goose name. -/
def gooseKeywords : List String :=
  ["import", "namespace", "struct", "enum", "type", "fn", "thread_fn", "export", "simd",
   "recursive", "let", "var", "extern", "const", "pad", "reusable", "if", "else", "while", "for",
   "in", "loop", "block", "guard", "defer", "match", "return", "break", "continue", "as", "true",
   "false", "null", "self", "bool", "varint", "i8", "i16", "i32", "i64", "u8", "u16", "u32",
   "u64", "f32", "f64"]

/-- Whether a Lean token could be a Goose name: `[A-Za-z_][A-Za-z0-9_]*`, not a keyword. -/
def gooseName (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun c => c.isAlphanum || c == '_')
      && s != "_" && !gooseKeywords.contains s
  | [] => false

/-- The binder names of a function type, outermost first. -/
def binderNames : Lean.Expr → List Lean.Name
  | .forallE n _ b _ => n :: binderNames b
  | _ => []

-- Every keyword of Lean's token table (with `import Lean`, a superset of what a generated
-- module sees; no namespace opened, whose scoped syntax a generated module would not see
-- either) that Goose allows as a name is a parameter of `kw_params`, which hiss quoted for
-- Lean to accept it. On a toolchain with a keyword hiss does not know, this fails.
run_cmd do
  let env ← Lean.getEnv
  let some ci := env.find? `HissTests.Gen.LeanNames.kw_params
    | throwError "HissTests.Gen.LeanNames.kw_params is missing"
  let params := binderNames ci.type
  let missing := (Lean.Parser.getTokenTable env).values.toList.filter fun t =>
    gooseName t && !params.contains (Lean.Name.mkSimple t)
  unless missing.isEmpty do
    throwError "keywords missing from LEAN_KEYWORDS (emit/lean_fmt.goose) and kw_params \
      (tests/fixtures/lean_names.goose): {missing}"

open HissTests.Gen.LeanNames in
-- Fields and variants named as what Lean declares in a type's namespace, primed (goose run:
-- `members 2 7 70 86`, `tags 1 2 3 0 true false 2`).
#guard
  let b := bump_rec { rec' := 1, mk' := 5 }
  (b.rec', b.mk', b.casesOn', members_sum (set_ctor_idx b 7)) == (2, 7, 70, 86)

open HissTests.Gen.LeanNames in
#guard [Tags.rec', .casesOn', .ofNat', .below'].map tag_code == [1, 2, 3, 0]
  && is_rec .rec' && !is_rec .mk' && third_tag_code == .ok 2

-- Types declared as hiss declares them, a structure and an enum, a variant with a payload and
-- one with a float.
structure ProbeStruct where
  x : Int64
  deriving DecidableEq, Repr, Inhabited

structure ProbeFloat where
  f : Float
  deriving BEq, Repr, Inhabited

inductive ProbeEnum where
  | a
  | b
  deriving DecidableEq, Repr, Inhabited

inductive ProbeAdt where
  | c (v : Int64)
  | d
  deriving DecidableEq, Repr, Inhabited

/-- The names Lean declared directly in a type's namespace but its fields or constructors. -/
def declaredMembers (env : Lean.Environment) (ty : Lean.Name) (own : List String) : List String :=
  env.constants.map₂.toList.filterMap fun (n, _) => match n with
    | .str p s => if p == ty && !own.contains s then some s else none
    | _ => none

-- Each name Lean declares in a structure's or an inductive type's namespace is primed as a
-- field of `Members` and as a variant of `Tags`, which name every entry of
-- LEAN_TYPE_MEMBERS. On a toolchain that declares a name hiss does not know, this fails.
run_cmd do
  let env ← Lean.getEnv
  let pre := `HissTests.LeanNamesProps
  let declared := declaredMembers env (pre ++ `ProbeStruct) ["x"]
    ++ declaredMembers env (pre ++ `ProbeFloat) ["f"]
    ++ declaredMembers env (pre ++ `ProbeEnum) ["a", "b"]
    ++ declaredMembers env (pre ++ `ProbeAdt) ["c", "d"]
  let primed (ty : Lean.Name) (m : String) : Bool :=
    env.contains (`HissTests.Gen.LeanNames ++ ty ++ Lean.Name.mkSimple (m ++ "'"))
  let missing := declared.eraseDups.filter fun m => !(primed `Members m && primed `Tags m)
  unless missing.isEmpty do
    throwError "names missing from LEAN_TYPE_MEMBERS (emit/lean_fmt.goose) and from Members and \
      Tags (tests/fixtures/lean_names.goose): {missing}"

end HissTests.LeanNamesProps
