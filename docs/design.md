# hiss Design

## Goals and priority

The primary goal is verifying Goose code in Lean 4, following the functional
model approach of Aeneas (Rust → Lean). Lean → Goose extraction is secondary
and scheduled for Phases 4 and 5 after the Goose → Lean pipeline covers real
Goose packages.

## Semantic model (Phase 0: release build)

`lean/Hiss/Prelude.lean` encodes Goose **release-build** scalar semantics
(`docs/goose_spec.md` §6.2 and §6.3) explicitly via Lean's `Int` operations
(`Int.tdiv`, `Int.emod`, `Int.fdiv`) and `BitVec.ofInt`:

- **Wrapping `+`, `-`, `*`:** signed and unsigned arithmetic wraps modulo
  $2^{\text{width}}$ in release builds (§6.2).
- **Truncating `/`:** `Hiss.div` aborts with `.divByZero` on a zero divisor. At
  signed 64-bit width, `i64.min / -1` aborts with `.overflow`; at narrower
  signed widths, `MIN / -1` wraps (§6.2).
- **Euclidean `%`:** `Hiss.emod` aborts with `.divByZero` on a zero divisor and
  returns a value in $[0, |b|)$ for every integer type. `i64.min % -1` yields
  `0` (§6.2).
- **Masked shifts:** `Hiss.shl` and `Hiss.shr` mask the shift count modulo the
  operand bit-width. `shr` uses `Int.fdiv`, producing arithmetic shift for
  signed types (`-7 >> 1 == -4`) and logical shift for unsigned types (§6.2).
- **Integer casts (`as` and `as!`):** per `docs/goose_spec.md` §6.3, `x as T`
  is range-checked only in debug builds and truncates/wraps silently in release
  builds; `x as! T` always wraps. The Phase 0 release model therefore emits
  wrapping `Hiss.cast` for both forms. `Hiss.castChecked` is already defined in
  `Prelude.lean` for a future `--debug` semantics mode.
- **Assertions:** `assert(c)` lowers to `Hiss.assert c : Res Unit`, returning
  `.error .assertFailed` when `c` is false.

## Embedded DSL strategy

`Hiss` serves as the shared embedded DSL inside Lean:

1. Goose → Lean emits definitions against `Hiss.Prelude` (and later array,
   region, and `ExceptT` combinators).
2. Proofs target those emitted definitions directly using Lean core tactics
   (`simp`, `omega`, `decide`, `#guard`).
3. In Phase 4, Lean → Goose will accept this DSL plus a restricted pure Lean
   fragment, making Goose → Lean → Goose round-tripping testable by equality
   modulo formatting.

## Feature mapping roadmap

| Goose feature | Lean encoding | Difficulty |
| --- | --- | --- |
| `i8..u64`, `bool`, `/`, `%`, shifts | `IntN`/`UIntN`, `Bool`, `Hiss.{div,emod,shl,shr}` | Done (Phase 0) |
| Multiple returns `-> A, B` | `Prod` (`A × B`) | Done (Phase 0) |
| `struct`, fixed/variable `enum`, case fns | `structure`, `inductive`, `match` | Easy (Phase 1) |
| `for`, `match`, recursion | `do` loops, `match`, `termination_by` | Medium (Phase 1) |
| Arrays and slices | `Array` / `(base, offset, len)` | Medium (Phase 2) |
| Index types `u32 in pool` | `{i // i < pool.size}` | Medium (Phase 2) |
| Bounds checks and `checkfree` | Proof obligations `i < a.size` | Medium (Phase 2) |
| `return E from f` | `ExceptT` tagged per target | Medium (Phase 3) |
| `defer`, nested fns | Lower at exits, thread state | Medium (Phase 3) |
| `T&` aliasing and roots | Region-per-root or explicit memory model | Hard (Phase 3) |
| Coroutines | Lowered state machine | Hard (future) |
| `thread_fn`, queues, `extern fn` | `opaque` declarations and axioms | Axioms only |
| `f32`/`f64`, `to_bytes`/`from_bytes` | `Float` / opaque | Out of scope |

## Aliasing strategy (Phase 3)

Goose has no exclusivity rule on mutable references, so Aeneas-style backward
functions do not apply directly everywhere. The Goose compiler already infers
static roots per specialization (`goose --export-facts` exposes `mut_params`).

- Where roots are exact and disjoint, translate mutations cleanly into a
  region-per-root pure return tuple.
- Where roots merge or are inexact, fall back to an explicit memory map keyed
  by region slot.

## Lean nested-action lifting pitfall

Lean's `do` elaborator hoists `(← e)` actions out of `&&`, `||`, and `if`
expression branches, which destroys Goose short-circuit evaluation. In Phase 0,
`sema/aborts.goose` rejects any function that contains a direct aborting
operator (`/`, `%`, `assert`) or a call to a may-abort callee inside `&&`,
`||`, an `IfExpr`, or a `while` condition. Statement-level `if` and `guard`
conditions remain allowed. Phase 1 will lower aborting short-circuit operands
into explicit branching `do` blocks.

## Per-function skip policy

`hiss` operates at function granularity:

- Every emitted `def` is complete and well-typed.
- Unsupported functions, and callers of skipped functions, are omitted from the
  generated module body and recorded as header comments:
  `-- hiss: skipped <name>: unsupported <reason> (<file>:<line>:<col>)`.
- Matching diagnostics are written to stderr.
- Exit code is `0` unless `--strict` is set, in which case any skipped function
  yields exit code `1`.

## Parser divergence from upstream `goose2rfc`

`frontend/parser.goose` fixes `bin_op_prec` to match Goose/Rust precedence
(`docs/goose_spec.md` §6.1 / Appendix D): `||` (1) < `&&` (2) < comparisons (3)
< `|` (4) < `^` (5) < `&` (6) < `<< >>` (7) < `+ -` (8) < `* / %` (9).
Upstream `goose2rfc` grouped bitwise and shift operators at the same level.
