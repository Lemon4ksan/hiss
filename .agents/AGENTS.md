# Agent rules: workflow, invariants, and verification (Part 2 of 2)

## Commit conventions and releases

- Use Conventional Commits (`feat:`, `fix:`, `refactor:`, `perf:`, `test:`,
  `docs:`, `chore:`).
- Keep Git history linear.
- Do not hand-edit `version.txt` or `CHANGELOG.md`; `release-please` manages
  version bumps (including the `x-release-please-version` line in `hiss.goose`).

## Verification and `goose-lit`

Run the full gate after code changes:

```powershell
just check            # goose-lit check .
just crap             # goose-lit crap . --threshold 25.0
just test             # goose-lit tests (includes basic.goose -O2 ground truth)
just build-cli        # builds bin/hiss.exe
just lean-gen-check   # verifies lean/HissTests/Gen/ matches hiss output
just anser-gen-check  # verifies lean/HissAnserProofs/Gen/ when anser checkout exists
just lean-test        # regenerates fixtures and builds Hiss, HissTests, HissAnserProofs
just fmt-check        # goose format --check .
just license-check    # python tools/licensing.py --check
```

Note: on Windows, `lean` and `lake` live under `$env:USERPROFILE\.elan\bin`.
New terminal sessions inherit it after `elan` setup.

## Domain invariants

1. **Never emit a partial Lean definition.** Unsupported constructs and callers
   of skipped functions are omitted and reported in both header comments and
   stderr diagnostics.
2. **Every `Hiss.Prelude` op cites `docs/goose_spec.md`.** Keep doc comments
   tied to the exact spec section (`§6.2`, `§6.3`, `§10.4`).
3. **Release-build semantics by default.** Wrapping `+ - *`, truncating `/`,
   Euclidean `%`, masked shift counts, wrapping `as` and `as!`, abort on
   division by zero, `i64.min / -1`, and out-of-bounds byte indexing.
   `--mode debug` opts into `Hiss.*Checked` and `Hiss.castChecked`.
4. **Deterministic Lean output.** Generated files must be byte-for-byte stable
   across runs.
5. **Golden files are generated.** Never hand-edit files under
   `lean/HissTests/Gen/` or `lean/HissAnserProofs/Gen/`; regenerate with
   `tools/lean_gen.py` and `tools/verify_anser.py`.
6. **Dual test coverage.** Every newly supported Goose construct needs both a
   Goose LIT emitter test in `tests/lean/` and Lean verification (`#guard` or
   theorems with zero `sorry`/zero `axiom`).
7. **No Mathlib dependency.** Keep `lean/` on Lean 4 core only so builds stay
   fast and self-contained.

## Code clarity invariants

- One short responsibility comment at the top of each file.
- Lower aborting operands inside `&&`, `||`, `IfExpr`, and `while` conditions
  in `emit/lean_ctrl.goose` using fixed `u8[..2048]` scratch buffers to satisfy
  Goose §7.8 recursion rules.
- Keep recursive locals scoped inside `{ ... }` blocks so growable `u8[>..]`
  buffers do not stay live across recursive calls.
- Emit `let _ := f x` / `let _ ← f x` for discarded call statements and
  `pure ()` at the end of `Unit` functions.
- Append `return default` (marked unreachable) after a terminal `loop` in a
  non-`Unit` function.
