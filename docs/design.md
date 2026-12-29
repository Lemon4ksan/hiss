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
  A `u8[>..]` or `u8[>..<]` result, alone or among several, is an `Array UInt8`
  too, as a `T[>..]` result is an `Array T`: a value the caller owns, built in
  its destination (§4.1, §7.3), which nothing aliases and nothing writes back.
  1-arg `.resize(n)` emits `Hiss.resizeShrink` (shrink-only); 2-arg
  `.resize(n, v)` emits `Hiss.resizeFill`; `pop_n` emits `Hiss.popN`; `move_from`
  checks equal lengths and preserves `src` (`Hiss.moveFrom`). Negative slice
  bounds (`val[^k..]`) emit `(Hiss.len base) - k`. `buf.cap` on growable buffers
  is skipped because `Array UInt8` has no static capacity.
- **Several results (§7.1):** a tuple (`A × B`), which `let a, b = f()` and
  `a, b = f()` receive, `return f()` forwards, and a call standing alone drops.
  Anywhere else one value goes (`let a = f()`, an argument, an operand, a
  body's final expression), Goose takes the first result; hiss would write the
  tuple, so such a call skips its function ("call with several results as a
  value").
- **Limited arrays `T[..k]` (§4.2, §4.4, §5.3):** also an `Array`. Growing one,
  a variable or a field, emits `Hiss.pushBounded`, `Hiss.appendBounded` or
  `Hiss.resizeFillBounded` with its capacity `k`. A value of another kind that
  builds or is assigned one (a `let`, an assignment, a by-value argument, a
  literal's field, a result) and may be longer than `k` is checked with
  `Hiss.toBounded`: `.error .outOfBounds` past the capacity, as Goose aborts. A
  `T[..]` takes its capacity from its first value, which its type does not give:
  assigning one is skipped.
- **Assertions and built-ins:** `assert(c)` lowers to `Hiss.assert c : Res Unit`,
  returning `.error .assertFailed` when `c` is false. `min`, `max`, `div_euclid`,
  `rem`, `abort`, and `panic` map to `Hiss` helpers. `print` stays skipped by
  default unless `--io` is passed.
- **`extern fn` (§7.10):** a C function, declared `opaque`: a constant of its
  translated type whose value no proof can see, which takes no axiom. Mutable
  parameters are results, as for any function. `extern pure fn` promises no
  effects, so it is a function of its arguments: `noncomputable opaque`, and a
  module declaring one is a `noncomputable section`, which marks its callers
  (`partial def` ones too) noncomputable, so evaluating them is refused rather
  than run with the type's default. Any other extern may have effects, an abort
  or a crash in C among them: under `--io` it is an `IO` action whose
  `@[implemented_by]` throws an error naming it and its C symbol, and its
  callers are `IO`; without `--io` it is skipped, and its callers say `use
  --io`. Its C may write past a reference into the array or struct around the
  referent, so it is never passed a reference parameter or a `for &x` binder
  (an element or a field is refused as a mutable argument already). An extern
  named as a builtin hiss models (`min`, `popcount`, ...) is not declared: its
  calls are the builtin.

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
| `const u8[:]`, `u8[>..]&`, `u8[>..]` results, scalar `T&`, `const u8[:][:]` | `Array`, `Hiss.{len,get,resizeShrink,resizeFill}`, tuple rebind | Done |
| `simd`/`inline`, generic fns, `default<T>()`, `StringLit` | Monomorphized `def` (`f__u8_128`), `Array.replicate`, byte `#[...]` | Done |
| Recursion, overloads, tagged `enum`, tail `match` | `partial def`, param-type mangling, `inductive` fields | Done |
| Block-scoped `defer`, recursive lvalues, `f32`/`f64` | Watermarked LIFO defer, nested updates, `Float32`/`Float` | Done |
| `const` bool/struct LUTs, `[v; n]` defaults, `val[^1..]` | Unescaped `#[true, false]`, struct lits, `Hiss.len - k` | Done |
| `checkfree` facts, static `CapArray` enforcement | `CapArray` / obligations | Planned (Phase 2) |
| Index types `u32 in pool` | `{i // i < pool.size}` | Planned (Phase 2) |
| `return E from f`, general `T&` aliasing, nested fns | `ExceptT`, region model, state threading | Planned (Phase 3) |
| Coroutines | Lowered state machine | Hard (future) |
| `extern fn`, `extern pure fn`, `extern "lib" { ... }` | `noncomputable opaque`; `opaque ... : IO` (`--io`) | Done |
| `thread_fn`, queues | `opaque` declarations and axioms | Axioms only |
| `to_bytes`/`from_bytes`, `--io` Lean `IO` lowering | `opaque` / `IO` backend | Planned |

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
branching `do` blocks using fixed-capacity `u8[..4096]` scratch buffers so
emitted code preserves exact Goose evaluation order. `defer` lowering uses a
growable watermarked stack so nested blocks, `break`, `continue`, `return`, and
tail expressions execute defers LIFO without leaking across sibling branches.

A call that writes a variable through a mutable reference argument, and
`xs.pop()`, are written as statements before the one holding them (`let (_h1,
_h0) := f a` then `a := _h0`). Goose evaluates operands, arguments, fields and
results left to right, and reads a by-value operand before the operands after
it run (§2, §7.3), so an operand to their left that reads the variable is bound
to a temporary first (`let _h0 := a`), as are a compound assignment's old value
and an element assignment's index. A slice or a reference is read where it is
used, as Goose reads it; but a slice keeps the length its array had, so a slice
of a growable or limited array, or a slice expression (which hiss copies),
before an operand that writes the array skips the function.

## Blocks that reach their end

`guard` guards the rest of the block it is in (`docs/goose_spec.md` §6.4):
`guard c; rest` is `if c { rest }`, and `guard c else { s } rest` is
`if c { rest } else { s }`. `emit/lean.goose` writes such a guard as that `if`,
the rest of the block in its `then` branch (`write_guard_rest`): a block of its
own for the defers declared in it, and in a `for &x` body each branch writes the
element back. A guard whose else leaves on every path (`return`, `break`,
`continue`, `abort()`, `panic()`, a `loop` no `break` leaves, or an `if` whose
branches all leave; `block_leaves` in `sema/aborts.goose`) is written
`if !(c) then s` with the rest after it, which means the same. `block_leaves`
errs toward "may reach its end" (a `match`, a block and other loops are not
looked into), which costs a level of nesting, never a meaning.

A `loop` reaches its end where a `break` leaves it, rather than a loop or
`block` inside it (`loop_falls`): the block it ends then runs its defers, and a
`for &x` body its write-back, after the loop, and `return default` follows only
a function's last loop that no `break` leaves. Unsure, a loop counts as
reaching its end. A `break` that leaves a `block { }` skips its function: hiss
writes the block's statements in line, where Lean's `break` would leave the
loop around them. So does a `break` with a value, which hiss would drop.

## Repository layout for downstream proofs

`hiss` keeps `lean/Hiss/` (core Prelude and tests), `lean/HissTests/` (golden
generated modules including `Gen/Hex.lean`), `lean/HissIcuProofs/`, and a
compact 6-module `lean/HissAnserProofs/` showcase. Downstream packages host
their own proof suites (`goose-wing/lean/WingProofs` and
`anser/lean/AnserWebProofs`) consuming `hiss` via Lake `subDir = "lean"`.

## Monomorphization and unlock results

`hiss.goose` runs a deterministic generic-function monomorphization pass
(depth cap 16) over `GenericParam`/`GenericArg` ranges before typechecking,
substituting `default<T>()` to concrete array types (`default<u8[128]>()`) and
recording canonical mangled names (`encode_blocks__u8_128`,
`decode_blocks__u8_64`). `sema/types.goose` keeps binary arithmetic at operand
width before applying implicit widening (`b - '0'` wraps at `u8` before widening
to `UInt32`), skips `buf.cap` on growable buffers, allows returning non-aliasing
`const` input slices alongside mutable buffer params, and types implicit tail
expressions (`stdlib/binary.goose`).

Verified `hiss check` unlock deltas vs `v0.4.1`: `hex.goose` 2/7 → 10/10
(`--strict`), `anser/dom/policy.goose` 4/42 → 45/45,
`anser/css/rule_index.goose` 4/47 → 75/105, `anser/runtime/csp/csp.goose`
8/42 → 38/58, `anser/selector/parser.goose` 9/39 → 29/42,
`anser/storage/wal.goose` 5/42 → 23/42, `stdlib/binary.goose` 33/81 → 63/81,
`goose-wing/h1/wire.goose` 6/64 → 65/121, `goose-wing/core/url/ip.goose`
12/43 → 47/72, `goose-wing/http/headers/chunked_fsm.goose` 13 → 31/34,
`goose-wing/http3/qpack_codec.goose` 9 → 17/20, and
`goose-icu/kernel/utf8.goose` 16/16.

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

## Skip policy

`hiss` translates every top-level declaration of the files it translates,
or reports it:

- Every emitted declaration (`def`, `structure`, `inductive`, `abbrev`) is
  complete and well-typed.
- The module declares every struct, enum, type alias (an `abbrev`) and
  constant hiss translates, whether a translated function uses it or not, so
  that it mirrors the file and proofs can name them.
- Unsupported functions, and callers of skipped functions, are omitted from the
  generated module body and recorded as header comments:
  `-- hiss: skipped <name>: unsupported <reason> (<file>:<line>:<col>)`.
- Any other declaration hiss leaves out is recorded alike, after the
  functions, with the keyword that declares it:
  `-- hiss: skipped struct Opt: unsupported field Opt.a: i64? (f.goose:1:14)`.
  These are structs and enums of a type hiss does not translate (the field
  or variant why), type aliases of one, constants it cannot declare at their
  type (an initializer a `def` cannot evaluate: a call, an operation that may
  abort), and global variables. A function using one is skipped, naming it.
- An `extern fn` has no body: it is declared opaque and listed in the header
  as `-- hiss: opaque <name>: ...`, or `-- hiss: builtin <name>: ...` when its
  calls are a `Hiss` builtin; `hiss check` reports it as `opaque (pure)`,
  `opaque (io)` or `builtin`, with its C symbol. An opaque one counts as a
  function translated, an extern with effects skipped without `--io` as one
  left out, with its reason, and a builtin one on its own.
- Matching diagnostics are written to stderr. `hiss check` lists a line per
  function (`ok (pure) f`, `opaque (pure) g = "sym"`, `skip f: unsupported
  ...`), then one per other declaration left out (`skip struct Opt:
  unsupported ...`). Both commands end with a summary on stderr: `hiss:
  translated 4 of 8 functions (1 opaque extern); left out 4 functions, 1
  struct, 1 global; 1 builtin extern fn`.
- Under `--fn`, the module holds the selected functions and what they use,
  and only those functions are reported.
- Exit code is `0` when everything is translated or reported; a skip is not
  an error. With `--strict`, anything left out, a function or another
  declaration, yields exit code `1`; an opaque or builtin extern is not left
  out. An error in the source (a declaration hiss does not parse) yields `1`
  without it, and an unreadable input or unwritable output `2`.

## Parser divergence from upstream `goose2rfc`

`frontend/parser.goose` fixes `bin_op_prec` to match Goose/Rust precedence
(`docs/goose_spec.md` §6.1 / Appendix D): `||` (1) < `&&` (2) <
`== != .== .!= ~=` (3) < `< <= > >=` (4) < `|` (5) < `^` (6) < `&` (7) <
`<< >>` (8) < `+ -` (9) < `* / %` (10), with postfix `as`/`as!` binding tighter
than unary `- ! ~ &`. Upstream `goose2rfc` grouped bitwise and shift operators
at the same level.
