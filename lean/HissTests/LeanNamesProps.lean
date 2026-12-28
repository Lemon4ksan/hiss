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

end HissTests.LeanNamesProps
