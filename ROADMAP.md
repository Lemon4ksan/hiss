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

- [x] Value-field `struct` and plain unit-variant `enum` → `structure` /
  `inductive`, plus scalar top-level `const` definitions.
- [x] `for` loops over ranges and byte slices, and `match` statements/expressions.
- [x] Implicit integer widening (`docs/goose_spec.md` §6.3) via `sema/types.goose`.
- [x] Lowering of aborting operands under `&&`, `||`, `IfExpr`, and `while`
  conditions into explicit branching `do` blocks (`emit/lean_ctrl.goose`).
- [x] Opt-in `--mode debug` semantic mode using `Hiss.castChecked` and checked
  signed `+`/`-`/`*`/unary `-`/`/`.
- [x] Selective translation (`--fn <glob,...>`) with transitive callee closure
  and cross-file `--follow-imports` / `--root`.
- [x] Tagged `enum` payloads, recursion via `partial def`, and canonical
  parameter-type overload mangling (`name_arity` / type suffixes).
- [x] `simd fn` and `inline fn` modifiers, generic function monomorphization
  (e.g. `encode_blocks<u8[128]>` → `encode_blocks__u8_128`), `default<T>()`,
  `StringLit` / `"""..."""` raw strings, multi-return destructuring assignment,
  and nested `match` / tail `match` lowering.
- [x] `f32`/`f64` emission (`Float32`/`Float`, dropping `DecidableEq` on float
  types) and opt-in `--io` flag for `print`.
- [x] Full `hex.goose` translation (10/10 functions under `--strict`, including
  5 monomorphized block specializations).
- [x] `extern fn` as `opaque` declarations without axioms: `extern pure fn`
  noncomputable, others `IO` actions under `--io`, `extern "lib" { ... }`
  members alike.
- [ ] Recursion termination/fuel modes (`termination_by` / explicit `fuel`)
  and `coro fn` lowering.

## Phase 2: Arrays, slices, and proof obligations

- [x] Read-only byte slices (`const u8[:]`), mutable byte builders (`u8[>..]&`),
  bounds-checked `Hiss.get` / `Hiss.len`, and mutable scalar ref params (`T&`)
  with tuple rebinding.
- [x] Growable byte array results (`u8[>..]`, `u8[>..<]`, a function's only
  result) as `Array UInt8` values, as `T[>..]` results already were.
- [x] Real-world verification suite (`lean/HissAnserProofs/` 6-module showcase,
  `lean/HissIcuProofs/`, `lean/HissTests/Gen/Hex.lean`). Repo-specific suites
  (`goose-wing/lean/WingProofs`, `anser/lean/AnserWebProofs`) live inside their
  own repositories via Lake `subDir = "lean"`.
- [x] Nested slices (`const u8[:][:]`), negative slice bounds (`val[^1..]`),
  slice returns with non-aliasing `const` input params alongside mutable
  buffers, `const` bool/struct-array LUTs, `[v; n]` struct defaults,
  `Hiss.resizeShrink` / `Hiss.resizeFill` / `Hiss.moveFrom` / `Hiss.popN`,
  `for &x` / `for x, i` binders, and `min`/`max`/`div_euclid`/`rem`/`abort`.
- [x] Fixed soundness bugs: release `widen` order (`b - '0'` at `u8` before
  widening), `bounded_loops` (`i64` overflow and mutation checks), `u64` range
  bounds, `buf.cap` skip, Appendix D precedence, `write_le_u16` array exprs,
  and block-scoped `defer` LIFO lowering.
- [x] Measured `hiss check` unlock deltas (vs `v0.4.1`):
  - `hex.goose`: 2/7 → 10/10 (`--strict`)
  - `anser/dom/policy.goose`: 4/42 → 45/45
  - `anser/css/rule_index.goose`: 4/47 → 75/105
  - `anser/runtime/csp/csp.goose`: 8/42 → 38/58
  - `anser/selector/parser.goose`: 9/39 → 29/42
  - `anser/storage/wal.goose`: 5/42 → 23/42
  - `stdlib/binary.goose`: 33/81 → 63/81
  - `goose-wing/h1/wire.goose`: 6/64 → 65/121
  - `goose-wing/core/url/ip.goose`: 12/43 → 47/72
  - `goose-wing/http/headers/chunked_fsm.goose`: 13 → 31/34
  - `goose-wing/http3/qpack_codec.goose`: 9 → 17/20
  - `goose-icu/kernel/utf8.goose`: 16/16
- [ ] General variable/bounded array capacity types (`T[k]`, `T[]`, `T[>..<]`)
  enforced in Lean types, and sub-slice alias write-backs (`stdlib/base64.goose`).
- [ ] Bounds-check facts from `goose --export-facts` emitted as Lean proof
  obligations (`i < a.size`).
- [ ] Index types (`u32 in pool`) → subtypes `{i // i < pool.size}`.
- [ ] Suggesting `assert` preconditions to unlock `checkfree`.

## Phase 3: References, effects, and scoping

- [ ] Reference translation using static root analysis and `mut_params`.
- [ ] Region-per-root pure encoding for exact roots; explicit memory map for
  merged roots.
- [x] Block-scoped `defer` lowering (LIFO at block end, `break`, `continue`,
  `return`, and tail expressions; growable watermarked defer stack).
- [x] Recursive `lvalue` updates (`a.b.c = v`, `a.b[i] = v`, `arr[i][j] = v`).
- [ ] `return E from f` → `ExceptT` tagged per target function.
- [ ] Nested functions via explicit free-variable state threading.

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
- Semantics of arbitrary C `extern fn` declarations (declared `opaque`: their
  type, no value and no axiom).
- Binary layout guarantees for `to_bytes` / `from_bytes`.
