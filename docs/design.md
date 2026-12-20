# hiss Design

## Goals and priority

The primary goal is verifying Goose code in Lean 4, following the functional
model approach of Aeneas (Rust → Lean). Lean → Goose extraction is secondary
and scheduled for Phases 4 and 5 after the Goose → Lean pipeline covers real
Goose packages.

## Semantic model (release default and `--mode debug`)

`lean/Hiss/Prelude.lean` encodes Goose **release-build** semantics
(`docs/goose_spec.md` §6.2, §6.3, §10.4) explicitly via Lean's `Int` operations
(`Int.tdiv`, `Int.emod`, `Int.fdiv`) and `BitVec.ofInt`, plus opt-in checked
helpers for `--mode debug`:

- **Wrapping `+`, `-`, `*`:** signed and unsigned arithmetic wraps modulo
  $2^{\text{width}}$ in release builds (§6.2). Under `--mode debug`, signed
  `+`, `-`, `*`, unary `-`, and `/` switch to `addChecked`, `subChecked`,
  `mulChecked`, `negChecked`, and `divChecked`, returning `.error .overflow` on
  signed overflow.
- **Truncating `/`:** `Hiss.div` aborts with `.divByZero` on a zero divisor. At
  signed 64-bit width, `i64.min / -1` aborts with `.overflow`; at narrower
  signed widths, `MIN / -1` wraps in release builds (§6.2).
- **Euclidean `%`:** `Hiss.emod` aborts with `.divByZero` on a zero divisor and
  returns a value in $[0, |b|)$ for every integer type. `i64.min % -1` yields
  `0` (§6.2).
- **Masked shifts:** `Hiss.shl` and `Hiss.shr` mask the shift count modulo the
  operand bit-width. `shr` uses `Int.fdiv`, producing arithmetic shift for
  signed types (`-7 >> 1 == -4`) and logical shift for unsigned types (§6.2).
- **Integer casts and implicit widening (§6.3):** `sema/types.goose` records
  implicit integer widenings in `AstNode.coerce_ty` and emits `Hiss.cast`.
  Release mode emits wrapping `Hiss.cast` for both `as` and `as!`; `--mode debug`
  emits `Hiss.castChecked` for `as`.
- **Slices, byte builders, and bounds checks (§10.4):** `const u8[:]` and
  `u8[>..]&` lower to `Array UInt8`. `Hiss.len` returns `Int64.ofNat a.size`,
  `Hiss.get` returns `.error .outOfBounds` when `i < 0` or `i >= a.size`, and
  `u8[>..]&` parameters return updated arrays via tuple rebinding at call sites.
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
| `i8..u64`, `bool`, `/`, `%`, shifts | `IntN`/`UIntN`, `Bool`, `Hiss.{div,emod,shl,shr}` | Done |
| Multiple returns `-> A, B` | `Prod` (`A × B`) | Done |
| Implicit widening & `--mode debug` | `Hiss.cast`, `Hiss.*Checked` | Done |
| Value `struct`, plain `enum`, scalar `const` | `structure`, `inductive`, `def` | Done |
| `for`, `match`, aborting `&&`/`||`/`if` | `Hiss.rangeCount`, `match`, monadic lowering | Done |
| `const u8[:]`, `u8[>..]&`, scalar `T&` | `Array UInt8`, `Hiss.{len,get}`, tuple rebind | Done |
| Recursion, overloads, tagged `enum` | `partial def` / `termination_by`, mangling | Planned (Phase 1) |
| General `T[k]`, `T[]`, `T[:]`, `checkfree` facts | `Array` / `(base, offset, len)` + obligations | Planned (Phase 2) |
| Index types `u32 in pool` | `{i // i < pool.size}` | Planned (Phase 2) |
| `return E from f`, `defer`, general `T&` aliasing | `ExceptT`, exit lowering, region model | Planned (Phase 3) |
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

## Short-circuit and conditional lowering

Lean's `do` elaborator hoists `(← e)` actions out of `&&`, `||`, and `if`
expression branches, which breaks Goose short-circuit evaluation.
`emit/lean_ctrl.goose` detects aborting operands with `needs_sc_lower` and
lowers `&&`, `||`, `if` expressions, and `while` conditions into explicit
branching `do` blocks using fixed-capacity `u8[..2048]` scratch buffers so
emitted code preserves exact Goose evaluation order.

## Findings from `anser` browser verification

Running `hiss` and Lean 4 core (`Std.Tactic.BVDecide`) against 6 `anser`
modules surfaced two real integer-wrap edge cases:

1. `anser/selector/matcher.goose` (`sel_matches_an_plus_b`): with `idx = 1`,
   `a = 1`, and `b = -2147483648`, 32-bit release subtraction wraps
   `diff = 1 - (-2147483648)` to `-2147483647 < 0`, returning `false` even
   though `1 = 1 * 2147483649 + (-2147483648)`. Proven as
   `sel_an_plus_b_i32_wrap_bug` in `lean/HissAnserProofs/SelectorProps.lean`.
2. `anser/storage/wal.goose` (`decode_u32_le`): checks `pos + 4 <= src.len`
   instead of `4 <= src.len - pos`, so `pos + 4` wraps negative near `i64.max`.
   Reflected in the precondition of `decode_u32_le_short` in
   `lean/HissAnserProofs/WalProps.lean`.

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
