# Roadmap

## Completed baseline (`v0.1.0`, Phase 0)

- [x] Repo scaffold matching personal Goose project conventions (`Justfile`,
  `goose-lit`, `release-please`, CI with Lean job).
- [x] Trimmed `goose2rfc` frontend with fixed Rust/Goose operator precedence
  (`docs/goose_spec.md` §6.1) and in-memory parsing API.
- [x] Scalar Goose → Lean 4 emitter (`bool`, `i8..i64`, `u8..u64`, multiple
  returns, `while`/`loop`/`break`/`continue`, `guard`, `if`, UFCS, `assert`).
- [x] May-abort effect analysis, call-graph cycle detection, nested-action
  lifting guard, and topological ordering.
- [x] `lean/Hiss/Prelude.lean` encoding Goose release-build semantics (§6.2–6.3)
  with `#guard` checks and Lean theorems verified against Goose `-O2` output.

## Phase 1: Algebraic types and control flow

- [ ] `struct` and plain `enum` (fixed and variable mode) → `structure` /
  `inductive`.
- [ ] `for` loops over ranges and `match` statements/expressions.
- [ ] Recursion via `partial def` and optional `termination_by` templates.
- [ ] Overload resolution and deterministic name mangling.
- [ ] Lowering of aborting operands under `&&`, `||`, `IfExpr`, and `while`
  conditions into explicit branching `do` blocks.
- [ ] Optional `--debug` semantic mode using `Hiss.castChecked` and checked
  signed `+`/`-`/`*`.

## Phase 2: Arrays, slices, and proof obligations

- [ ] Fixed and growable arrays (`T[k]`, `T[]`, `T[>..]`, `T[>..<]`) and slices
  `T[:]`.
- [ ] Bounds-check facts from `goose --export-facts` emitted as Lean proof
  obligations (`i < a.size`).
- [ ] Index types (`u32 in pool`) → subtypes `{i // i < pool.size}`.
- [ ] Suggesting `assert` preconditions to unlock `checkfree`.

## Phase 3: References, effects, and scoping

- [ ] Reference translation using static root analysis and `mut_params`.
- [ ] Region-per-root pure encoding for exact roots; explicit memory map for
  merged roots.
- [ ] `return E from f` → `ExceptT` tagged per target function.
- [ ] `defer` lowering at every exit and nested functions via state threading.

## Phase 4: Lean exporter and DSL round-tripping

- [ ] Lean-side Lake library exporting elaborated definitions (JSON) with
  `@[hiss]` and `#hiss_check`.
- [ ] Lean → Goose emitter for the `Hiss` DSL subset.
- [ ] Goose → Lean → Goose round-trip test suite.

## Phase 5: General Lean extraction

- [ ] LCNF consumer targeting Goose.
- [ ] Defunctionalization of closures to `enum` + case functions.
- [ ] Translation of persistent structures to `slot_pool` / `slice_pool`.

## Out of scope

- Thread interleaving proofs for `thread_fn` and typed queues.
- Bit-exact IEEE-754 floating-point proofs.
- Semantics of arbitrary C `extern fn` declarations (modeled as axioms only).
- Binary layout guarantees for `to_bytes` / `from_bytes`.
