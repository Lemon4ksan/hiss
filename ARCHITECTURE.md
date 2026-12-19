# Architecture

`hiss` is a Goose-to-Lean 4 translator written in Goose, paired with a small
Lean 4 runtime library (`lean/Hiss`).

## Data flow

```text
.goose source
  -> frontend/lexer.goose     (tokens with 1-based line:col spans)
  -> frontend/parser.goose    (flat index-tree AST in model/db.goose)
  -> frontend/hir.goose       (symbols, cast targets, function metadata)
  -> sema/aborts.goose        (validation, cycle detection, may-abort fixpoint, topo sort)
  -> emit/lean_fmt.goose      (types, operators, literals, keyword mangling, namespaces)
  -> emit/lean.goose          (deterministic Lean 4 emission + diagnostics)
  -> .lean module using lean/Hiss/Prelude.lean
```

## Module map

| Path | Role |
| --- | --- |
| `model/db.goose` | Arena types (`CompilerDb`, `AstNode`, `Token`, `Symbol`, `FunctionMeta`) and slice helpers |
| `config/loader.goose` | Translation configuration struct and bounded string helpers |
| `frontend/` | Lexer, flat index-tree parser, import graph walker, and HIR symbol resolution |
| `sema/aborts.goose` | Phase 0 scalar validator, overload/cycle rejection, may-abort fixpoint, topological sort |
| `emit/lean_fmt.goose` | Lean formatting helpers (types, operators, literals, `«keyword»` mangling, namespace derivation) |
| `emit/lean.goose` | Lean module emitter with per-function skip comments and diagnostics |
| `hiss.goose` | Public library API (`lean_of_source`, `lean_of_file`, `check_file`, `version`) |
| `cli/main.goose` | Standalone `hiss` CLI (`lean`, `check`, `--version`) |
| `lean/Hiss/` | Lean 4 runtime semantics library (`Prelude.lean`) and `#guard` suite (`Tests.lean`) |
| `lean/HissTests/` | Golden generated fixture modules (`Gen/`) and handwritten proofs (`Props.lean`) |
| `tools/lean_gen.py` | Regenerates and verifies golden files under `lean/HissTests/Gen/` |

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
