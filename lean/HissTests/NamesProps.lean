-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Goose names that Lean or hiss's output gives a meaning to, primed in `HissTests.Gen.Names`.
import Lean
import HissTests.Gen.Names
import HissTests.LeanNamesProps

namespace HissTests.NamesProps

open HissTests.Gen.Names

-- goose run: `pattern_params 2833`, `pattern_binders 2398`, `output_params 820 3`,
-- `shape_code 3 2`, `temp_locals 7 11`, `decls 21 1 5`.
#guard pattern_params 1 2 3 4 5 6 7 8 9 10 == 2833
#guard pattern_binders 3 == 2398
#guard output_params 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29
  30 31 32 33 34 35 36 37 38 39 40 #[97, 98, 99] true == (820, 3)
#guard shape_code (.Circle 1) == 3 && shape_code .Dot == 2
-- The locals named `_m` and `_h0`, `_h1` keep their values beside hiss's own temporaries.
#guard temp_locals 0 == .ok (7, 11)
#guard decl_sum 1 == 21 && push_one #[] == #[1] && Unit' == 5

/-- What a pattern in a generated module (`open Hiss`, in its own namespace) makes of the name:
a constructor or `[match_pattern]` constant, or several declarations, rather than a new variable
(`Lean.Elab.Term.CollectPatternVars`). -/
def patternTakes (env : Lean.Environment) (s : String) : Bool :=
  let rs := (Lean.ResolveName.resolveGlobalName env {} `HissTests.Gen.Names
    [Lean.OpenDecl.simple `Hiss []] (Lean.Name.mkSimple s)).filter (·.2.isEmpty)
  match rs.map (·.1) |>.eraseDups with
  | [f] => match env.find? f with
    | some (.ctorInfo _) => true
    | some _ => Lean.hasMatchPatternAttribute env f
    | none => false
  | [] => false
  | _ => true

-- Every name a pattern takes so, of those a generated module can name without a namespace
-- (root declarations, aliases, Hiss's), that Goose allows as a name is a parameter of
-- `pattern_params`, primed; and no primed name is taken so. On a toolchain or a Hiss with
-- another such name, this fails: add it to LEAN_PATTERN_NAMES (emit/lean_fmt.goose) and
-- `pattern_params` (tests/fixtures/names.goose).
run_cmd do
  let env ← Lean.getEnv
  let mut names : Array String := #[]
  for (n, _) in env.constants.toList do
    match n with
    | .str .anonymous s => names := names.push s
    | .str (.str .anonymous "Hiss") s => names := names.push s
    | _ => pure ()
  for (a, _) in (Lean.aliasExtension.getState env).toList do
    match a with
    | .str .anonymous s => names := names.push s
    | _ => pure ()
  let some ci := env.find? `HissTests.Gen.Names.pattern_params
    | throwError "HissTests.Gen.Names.pattern_params is missing"
  let params := HissTests.LeanNamesProps.binderNames ci.type
  let taken := names.toList.eraseDups.filter fun s =>
    HissTests.LeanNamesProps.gooseName s && patternTakes env s
  let missing := taken.filter fun s => !params.contains (Lean.Name.mkSimple (s ++ "'"))
  unless missing.isEmpty do
    throwError "pattern names missing from LEAN_PATTERN_NAMES (emit/lean_fmt.goose) and \
      pattern_params (tests/fixtures/names.goose): {missing}"
  let primedTaken := params.filter fun p => patternTakes env p.toString
  unless primedTaken.isEmpty do
    throwError "primed names a pattern does not bind: {primedTaken}"

end HissTests.NamesProps
