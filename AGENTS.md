# Agent rules and repository architecture (Part 1 of 2)

## Repository architecture and module map

`hiss` translates Goose programs into Lean 4 verification models. Release-build
semantics (`docs/goose_spec.md` §6.2, §6.3, §10.4) are default, with opt-in
`--mode debug` for checked signed ops and range-checked `as` casts.

| Path | Responsibility |
| --- | --- |
| `model/db.goose` | Flat index-tree AST/token/symbol arena (`CompilerDb`), `TyKind`, and slice helpers |
| `config/loader.goose` | `Config` struct (`debug_mode`, `follow_imports`) and bounded string helpers |
| `frontend/lexer.goose` | Comment-stripping Goose lexer with 1-based line:col spans |
| `frontend/parser.goose` | Precedence-climbing Goose parser (`for`, `match`, struct defaults, `..`, §6.1) |
| `frontend/imports.goose` | Import graph resolver and `add_source_text` in-memory entry point |
| `frontend/hir.goose` | Symbol registration, cast target classification, function metadata |
| `sema/types.goose` | Type inference, §6.1 unification, and §6.3 implicit integer widening (`coerce_ty`) |
| `sema/aborts.goose` | Validator, `--fn` closure, cycle check, may-abort fixpoint, topo sort, call cycles |
| `sema/terminates.goose` | Counted `while` loops and decreasing recursion written to terminate (`Hiss.trips`, `termination_by`) |
| `emit/lean_fmt.goose` | Types, operators, debug helpers, literals, `«keyword»` mangling, namespaces |
| `emit/lean_ctrl.goose` | Inline expression emitter and monadic short-circuit/conditional lowering |
| `emit/lean.goose` | Deterministic Lean 4 module emitter (`inductive`, `structure`, `def`, `for`, `match`, mut-refs) |
| `hiss.goose` | Package root and public API (`EmitOptions`, `lean_of_source*`, `lean_of_file*`, `check_file*`) |
| `cli/main.goose` | Standalone CLI (`lean`, `check`, `--fn`, `--mode`, `--follow-imports`, `--root`, `--strict`) |
| `lean/Hiss/Prelude.lean` | Lean 4 release and debug semantics library with `BitVec` simp lemmas (no Mathlib) |
| `lean/HissTests/` | Golden generated modules (`Gen/`) and handwritten proofs (`Props.lean`) |
| `lean/HissAnserProofs/` | Generated `anser` core models (`Gen/`, 6 modules / 34 fns) and Lean 4 proofs |
| `tools/lean_gen.py` | Regenerates and verifies golden files under `lean/HissTests/Gen/` |
| `tools/verify_anser.py` | Regenerates and verifies `lean/HissAnserProofs/Gen/` when `anser` checkout is present |

### Acyclic import rules (strict)

`model` ← `config` ← `frontend` ← `sema` ← `emit` ← `hiss.goose` ← `cli`.

- Never import upward across layers.
- Use package-root submodule imports (`import model.db;`, `import config.loader;`)
  inside `hiss` so consumers only write `import hiss from "..";`.
- Do not add `import pkg from "../..."` declarations inside library modules.

## Goose-First Design Gate (mandatory before hot-path or data-structure work)

Before adding new AST nodes, passes, or emitters:

1. Reuse flat arena arrays (`T[>..]`) and `i32` node indices inside `CompilerDb`.
   Never introduce recursive heap-like structures.
2. Keep functions small and readable to stay below the `goose-lit` CRAP ceiling
   of `25.0`.
3. Prefer deterministic traversal orders (declaration order and stable DFS) so
   generated Lean output never varies between runs.

### Anti-pattern -> Goose-Native pattern catalog

- Heap AST / pointer chasing -> flat `AstNode[>..]` arena with `first`/`last`/`next` indices.
- Returning formatted strings everywhere -> append into caller-owned `out: u8[>..]&`.
- Silently emitting `sorry` or stub Lean bodies -> skip the whole function and emit a diagnostic.
- Hand-computing expected test values -> print ground truth from `goose build -O2` and match it in `#guard`.
- Using `\u{...}` escapes in Goose strings -> write literal UTF-8 (`"←"`, `"×"`, `"«"`, `"»"`).

## Goose language rules and compiler idioms (`v2026.6`)

- Use `os::arg(i, buf)` (two arguments) and `os::write_stderr(s)` for CLI I/O.
- Construct dictionaries with `dictionary<K, V> {}`.
- Avoid redundant casts (`as i64` on `i32`, `as u8` on `u8 - 32`); `goose check` warns on them.
- Always include `// SPDX-License-Identifier: Apache-2.0` and
  `// Copyright (c) 2026 Lemon4ksan` at the top of `.goose`, `.py`, `.cmd`, and
  non-generated `.lean` files (`-- ` prefix for Lean).
