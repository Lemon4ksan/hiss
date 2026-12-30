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
  1-arg `.resize(n)` emits `Hiss.resizeShrink` (shrink-only); 2-arg
  `.resize(n, v)` emits `Hiss.resizeFill`; `pop_n` emits `Hiss.popN`; `move_from`
  checks equal lengths and preserves `src` (`Hiss.moveFrom`). Negative slice
  bounds (`val[^k..]`) emit `(Hiss.len base) - k`. `buf.cap` on growable buffers
  is skipped because `Array UInt8` has no static capacity.
- **Limited arrays `T[..k]` (§4.2, §4.4, §5.3):** also an `Array`. Growing one,
  a variable or a field, emits `Hiss.pushBounded`, `Hiss.appendBounded` or
  `Hiss.resizeFillBounded` with its capacity `k`. A value of another kind that
  builds or is assigned one (a `let`, an assignment, a by-value argument, a
  literal's field, a result) and may be longer than `k` is checked with
  `Hiss.toBounded`: `.error .outOfBounds` past the capacity, as Goose aborts. A
  `T[..]` takes its capacity from its first value, which its type does not give:
  assigning one is skipped.
- **Slices and references bound to a variable (§2, §3.8, §3.10, §4.1):** a slice
  views its array and a reference names its referent; "a reference or slice
  retains its address or view, not a snapshot of its contents" (§2). Such a
  local is the copy hiss takes where it is bound (`let s := (← Hiss.slice xs 0
  2)`), which is the same as long as nothing writes the storage before the
  local is read again, and stays so there, so that proofs over such code keep
  their shape. Where the function writes the storage and then reads the local
  (in the order statements run: a branch that returns leaves no write behind,
  a loop runs its body again), a slice is a `Hiss.View`, the bounds it covers,
  read out of the array at each use: `let s := (← Hiss.view xs 0 2)`, `(s.of
  xs)`, `Hiss.View.sub` for a slice of it and `Hiss.View.whole` for a whole
  array; a reference reads as its referent, and `&x` read as a value is `x`.
  A whole array bound to a variable of a slice type (`let s: u8[:] = buf`) is
  a slice of it too: a write through it, or a callee given it to write,
  writes the array, which skips the function ("write through reference
  binding", as for any slice local).
  A resizable array does not shrink while a view of it is live (§5.1, §5.2), so
  the array holds what the view covers. Skipped, the construct named: a view of
  an element or of a construct's value, a limited array that shrinks while
  viewed (its slots keep their values, §5.3, §9.4), a slice assigned another
  while viewed, a slice variable bound to slices of two places, a name declared
  again. A slice stored in a field or an element of a local is a copy hiss
  cannot follow: the array written while that local is live, or written through
  the local and then read, skips the function, as does a write into a
  parameter taken by value that holds a slice, or through a slice in a field of
  a value that is neither a mutable reference parameter (whose writes go back
  to its callers) nor such a local.
- **Arguments that may overlap (§2, §7.1, §9.1):** Goose has no exclusivity
  rule, so a callee that writes through one argument changes what another
  argument viewing the same storage reads, while hiss passes each argument as
  a value of its own. A function's translation thus means what Goose means
  where no argument it writes shares storage with another argument, and hiss
  checks that at each call it translates: a call that may hand a callee
  writing one argument (a mutable reference parameter) another reaching the
  same storage skips the function ("arguments that may overlap, one written
  by the callee", naming both). What an argument reaches is followed, as
  places (`buf`, `p.data`, `xs[`), through the variable its name is declared
  as: slice and reference locals and their assignments, locals holding
  slices and struct values holding one, a variable a callee stores a slice
  of another argument in, names bound together to one call's results, and
  `for` binders. A function's own parameters are taken to be apart, which
  the checks of its callers make true; a write through a holder reaches no
  `const` slice it holds; and a slice a translated function returns views
  no growable buffer it writes (slice_ret_avoids_mut_bufs). A whole slice
  `a[..]` given to a mutable slice parameter is `a`.
  `distinct` before a parameter's type (goose v2026.7; v2026.6 refuses it)
  promises that no other argument reaches that parameter's storage, which
  goose checks at every call: by variable (two fields or two ranges of one
  variable are refused too), and for two parameters of the calling function,
  one of which must be `distinct` there. hiss skips a call goose refuses,
  and a `distinct` parameter whose type holds no reference or slice, and
  translates the function as it would without `distinct`.
- **Assertions and built-ins:** `assert(c)` lowers to `Hiss.assert c : Res Unit`,
  returning `.error .assertFailed` when `c` is false. `min`, `max`, `div_euclid`,
  `rem`, `abort`, and `panic` map to `Hiss` helpers. `print` stays skipped by
  default unless `--io` is passed.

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
| `const u8[:]`, `u8[>..]&`, scalar `T&`, `const u8[:][:]` | `Array`, `Hiss.{len,get,resizeShrink,resizeFill}`, tuple rebind | Done |
| `simd`/`inline`, generic fns, `default<T>()`, `StringLit` | Monomorphized `def` (`f__u8_128`), `Array.replicate`, byte `#[...]` | Done |
| Recursion, overloads, tagged `enum`, tail `match` | `def` with `termination_by` (decreasing recursion), else `partial def`, a call cycle as one `mutual` block; param-type mangling, `inductive` fields | Done |
| Counted `while` loops | `for` over `Hiss.trips` (a counted range), else `let rec` with `termination_by` | Done |
| Block-scoped `defer`, recursive lvalues, `f32`/`f64` | Watermarked LIFO defer, nested updates, `Float32`/`Float` | Done |
| `const` bool/struct LUTs, `[v; n]` defaults, `val[^1..]` | Unescaped `#[true, false]`, struct lits, `Hiss.len - k` | Done |
| `checkfree` facts, static `CapArray` enforcement | `CapArray` / obligations | Planned (Phase 2) |
| Index types `u32 in pool` | `{i // i < pool.size}` | Planned (Phase 2) |
| `return E from f`, general `T&` aliasing, nested fns | `ExceptT`, region model, state threading | Planned (Phase 3) |
| Coroutines | Lowered state machine | Hard (future) |
| `thread_fn`, queues, `extern fn` | `opaque` declarations and axioms | Axioms only |
| `to_bytes`/`from_bytes`, `--io` Lean `IO` lowering | `opaque` / `IO` backend | Planned |

## Aliasing strategy (Phase 3)

Goose has no exclusivity rule on mutable references, so Aeneas-style backward
functions do not apply directly everywhere. The Goose compiler already infers
static roots per specialization (`goose --export-facts` exposes `mut_params`).

- Where roots are exact and disjoint, translate mutations cleanly into a
  region-per-root pure return tuple.
- Where roots merge or are inexact, fall back to an explicit memory map keyed
  by region slot.

Until then, each argument is a value of its own, and a call that may hand a
callee writing one argument another sharing its storage skips the function
(Semantic model, "Arguments that may overlap").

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

An element assignment resolves its destination first (§2), so Goose checks
the index before the right-hand side runs, and `Hiss.set` checks it after.
Where the right-hand side may abort otherwise than out of bounds (a division,
`assert`, a call that may abort), the index is checked first
(`Hiss.checkIndex`), and an index out of bounds is the abort reported, as Goose
reports it. Where both can only fail out of bounds, either order gives
`.outOfBounds`, and there is no check.

A `for` over an array iterates it in place (§6.5): each element is read at
its iteration, and a resizable or limited array's length before each
iteration, while Lean's `for x in xs do` iterates the `Array` it starts with.
Where the body writes the array, the loop goes over the indices and reads each
element there (`for _h0 in [0 : (xs).size] do let x := (← Hiss.get xs ...)`).
That needs a variable or field path whose length the body leaves alone; a body
that grows or shrinks the array, or writes an element or a slice expression it
walks, skips the function. A `for &x` loop writes `x` back at the end of each
iteration, where Goose writes through it at once, so a body that names the
array otherwise (but for its length) skips it too.

## Terminating loops and recursion

`sema/terminates.goose` finds the loops and recursive functions whose
termination follows from the code (goose_spec.md §6.4, §7.8), and the emitter
writes them as definitions Lean proves terminating, so that proofs can unfold
them: a `partial def` is opaque to Lean's kernel. A loop or function of any
other shape is written as before.

- A counted `while`: its condition starts with a comparison of an integer
  counter with a bound (`i < n`, `n > i`, `i > lo`, and `<=` or `>=` against
  a literal the counter's type keeps from wrapping when moved by one), the
  bound reads nothing the loop writes and can neither call nor abort, and
  every path round the loop (to its end or a `continue`) steps the counter
  once toward the bound (`i += 1`, `i++`, `i = i + 1`, or down). It stops
  within `Hiss.trips` iterations (the distance as a natural). A `guard`
  without an else, or whose else reaches its end, makes a loop not counted:
  Goose skips the rest of the block there (§6.4), and hiss writes the rest
  after the guard.
  - Exactly a counted range (the comparison is the whole condition; no
    `break`, `continue` or `return`): a `for` over `[0 : Hiss.trips i n]`,
    whose body steps the counter as before. It runs as many times as the
    `while`, in lock step.
  - Otherwise a `let rec _loopN` holding one iteration, which calls itself
    for the next: the variables the loop writes and that are declared
    outside it are its parameters and what it gives back, typed by
    `type_of%`; `break` gives them back, `continue` calls it, a `return`
    gives back `some` of the function's result (`Option`), which the call
    site returns. `termination_by Hiss.trips ...` and `decreasing_by
    all_goals hiss_up` (or `hiss_down`): Lean checks that each call is made
    with fewer trips left, so a shape found wrongly is rejected, not
    translated with another meaning. Not in a `partial def` (where Lean would
    make the `let rec` partial too), under `--io`, beside a `defer`, inside
    a `for &x` loop that writes back, around a call of the function itself,
    or where a step is in a branch that reaches its end: Lean's `do` joins
    the branches after their `if`, passing what they wrote as parameters,
    and the termination proof of the call after the join would not see the
    step.
- A recursive function that calls itself, and nothing that calls back into
  it: one parameter neither written nor declared again in the body, which
  every call back passes as `p - 1` under a guard (`p > lo`, an `if p <= lo`
  that returns, `guard p != 0`, `p == 0` returning first), as `p + 1` under
  a bound above it, or replaced by a remainder by it (`gcd(b, a % b)`):
  `def` with `termination_by Hiss.trips lo p`, `Hiss.trips p hi` or
  `Hiss.bits p` (its bits read unsigned), and `decreasing_by all_goals
  hiss_down` (`hiss_up`, `hiss_to_zero`, `hiss_remainder`). A guard counts
  where it calls nothing and cannot abort, so hiss writes it as the `if`
  Lean's termination proof reads. A function marked `recursive` that calls
  no function of a cycle is a plain `def`; one of a wider cycle stays a
  `partial def`. Under `--io` a function that calls itself stays one too.
- A call cycle of several functions (a strongly connected component of the
  call graph, `find_cycles` in `sema/aborts.goose`, Tarjan's algorithm) is
  one `mutual` block of `partial def`s in declaration order, written where
  its last function comes in topological order: after every function its
  functions call outside it, before every function calling it. Each of its
  functions is recursive, whichever the keyword marks (goose_spec.md §7.8
  marks the cycle's entry); Lean takes no `def` beside a `partial def` in one
  block. Under `--io`, each is in `IO` where one of them prints. Where one
  of them cannot be written, none is ("calls skipped fn").
- The termination proofs are Prelude lemmas (`Hiss.Step`: a step by one
  against a bound lowers `Hiss.trips`, a step down from a value other than
  zero lowers `Hiss.bits`, and so does a remainder by it), proved for the
  eight integer types, closed by the `hiss_compare` tactic from the guard in
  context. A scoped `wf_preprocess` lemma turns each bind of `Res` into
  `Hiss.bindOk` before Lean builds a well-founded definition, so that what an
  operation gave (`Hiss.emod a b = .ok r`) is in the termination proof's
  context; the definition's equations keep the bind.
- What proofs get: the equation lemma (`f.eq_1`, `f._loop0.eq_1`) is one
  step of the recursion or loop, and the functional induction principle
  (`f.induct`) follows its measure (lean/HissTests/TerminatingLoopsProps.lean).
  A counted range is a fold, which `Hiss.forIn_range_inv` reads.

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
(`docs/goose_spec.md` §6.1 / Appendix D): `||` (1) < `&&` (2) <
`== != .== .!= ~=` (3) < `< <= > >=` (4) < `|` (5) < `^` (6) < `&` (7) <
`<< >>` (8) < `+ -` (9) < `* / %` (10), with postfix `as`/`as!` binding tighter
than unary `- ! ~ &`. Upstream `goose2rfc` grouped bitwise and shift operators
at the same level.
