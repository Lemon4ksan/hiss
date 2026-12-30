# Architecture

`hiss` is a Goose-to-Lean 4 translator written in Goose, paired with a small
Lean 4 runtime library (`lean/Hiss`).

## Data flow

```text
.goose source
  -> frontend/lexer.goose     (tokens with 1-based line:col spans)
  -> frontend/parser.goose    (flat index-tree AST in model/db.goose)
  -> frontend/imports.goose   (optional --follow-imports graph loading)
  -> frontend/hir.goose       (symbols, cast targets, function metadata)
  -> sema/types.goose         (type inference, §6.1 unification, §6.3 widening)
  -> sema/aborts.goose        (validation, --fn closure, cycle check, may-abort fixpoint, topo sort, call cycles)
  -> sema/terminates.goose    (counted while loops, decreasing recursion: what terminates)
  -> emit/lean_fmt.goose      (types, operators, literals, keyword mangling, namespaces)
  -> emit/lean_ctrl.goose     (inline expression emission + monadic short-circuit lowering)
  -> emit/lean.goose          (deterministic Lean 4 emission + diagnostics)
  -> .lean module using lean/Hiss/Prelude.lean
```

## Module map

| Path | Role |
| --- | --- |
| `model/db.goose` | Arena types (`CompilerDb`, `AstNode`, `Token`, `Symbol`, `TyKind`, `FunctionMeta`) and slice helpers |
| `config/loader.goose` | Translation configuration struct (`debug_mode`, `follow_imports`) and bounded string helpers |
| `frontend/` | Lexer, flat index-tree parser (`for`, `match`, struct defaults, `..`), import graph walker, and HIR symbol resolution |
| `sema/types.goose` | Lexical type inference, operand unification (§6.1), and implicit integer widening annotations (`coerce_ty`, §6.3) |
| `sema/aborts.goose` | Feature validator, `--fn` transitive closure, overload/cycle rejection, may-abort fixpoint (`release`/`debug`), topological sort, call cycles for `mutual` blocks |
| `sema/terminates.goose` | Counted `while` loops and decreasing recursion (§6.4, §7.8): which loops become a `for` over their trips or a `let rec`, and which recursive functions a `def` with `termination_by` |
| `emit/lean_fmt.goose` | Lean formatting helpers (types, operators, debug helpers, literals, `«keyword»` mangling, namespace derivation) |
| `emit/lean_ctrl.goose` | Inline expression emitter (wrapping `coerce_ty` in `Hiss.cast`) and monadic lowering for aborting `&&`/`||`/`if` |
| `emit/lean.goose` | Lean module emitter (`inductive`, `structure`, top-level `def` consts, `for`, `match`, mut-ref rebind, skip diagnostics) |
| `hiss.goose` | Public library API (`EmitOptions`, `lean_of_source`, `lean_of_source_opts`, `lean_of_file_opts`, `check_file_opts`, `version`) |
| `cli/main.goose` | Standalone `hiss` CLI (`lean`, `check`, `--fn`, `--mode`, `--follow-imports`, `--root`, `--strict`, `--version`) |
| `lean/Hiss/` | Lean 4 runtime semantics library (`Prelude.lean` with `@[simp]`/`BitVec` lemmas) and `#guard` suite (`Tests.lean`) |
| `lean/HissTests/` | Golden generated fixture modules (`Gen/`) and handwritten proofs (`Props.lean`) |
| `lean/HissAnserProofs/` | Generated `anser` core models (`Gen/`, 6 modules / 34 functions) and Lean 4 proofs (`*Props.lean`) |
| `tools/lean_gen.py` | Regenerates and verifies golden files under `lean/HissTests/Gen/` |
| `tools/verify_anser.py` | Regenerates and verifies `lean/HissAnserProofs/Gen/` against an `anser` checkout (fails if absent unless `--allow-missing-anser` is passed) |

## Acyclic import order

`model` ← `config` ← `frontend` ← `sema` ← `emit` ← `hiss.goose` ← `cli`.

Internal modules use package-root submodule imports (`import model.db;`,
`import config.loader;`) so downstream consumers only need `import hiss from "..";`.

## Frontend provenance

The frontend (`model/db.goose`, `frontend/{lexer,parser,imports,hir}.goose`)
originated as a copy of `goose2rfc`'s Goose frontend, trimmed of protocol and
RFC specification tables. Divergences tracked in `hiss`:

- Fixed operator precedence in `frontend/parser.goose` (`bin_op_prec`) to match
  Rust/Goose (`docs/goose_spec.md` §6.1 / Appendix D): bitwise operators bind
  tighter than comparisons, and shifts bind tighter than `&`.
- Made `find_top_cast_op` left-associative.
- Added `AstNode.flags` (`FN_FLAG_RECURSIVE`, `FN_FLAG_GENERIC`,
  `FN_FLAG_EXTERN`, `RET_FLAG_FROM`), `CharLit`, `IfExpr`, `LoopStmt`,
  `BreakStmt`, and `ContinueStmt`.
- Fixed `WhileStmt` to parse and attach its condition expression as child 0.
- Added `add_source_text` for in-memory translation and testing.

## Future Lean exporter (Phase 4)

The reverse direction (Lean → Goose) cannot parse arbitrary Lean syntax in
Goose because Lean has extensible syntax, macros, and elaboration. Phase 4 will
add a small Lean-side Lake library that serializes elaborated definitions (or
LCNF) to JSON. `hiss` will consume that JSON and emit Goose code targeting the
same `Hiss` embedded DSL semantics.
