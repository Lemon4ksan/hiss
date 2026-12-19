model-id: unspecified

## Description

Provide a concise summary of the change. Link any related issues below.

Fixes # (issue)

## Type of change

- [ ] Bug fix (non-breaking change which fixes an issue)
- [ ] New feature (non-breaking change which adds functionality)
- [ ] Breaking change (fix or feature that breaks backwards compatibility)
- [ ] Performance improvement
- [ ] Refactoring (no functional changes)
- [ ] Documentation update

## Checklist

- [ ] `just check` passes (typecheck and CRAP checks)
- [ ] `just test` passes (all Goose LIT test suites)
- [ ] `just lean-gen-check` and `just lean-test` pass (golden Lean outputs and Lake builds)
- [ ] `goose format --check .` reports zero unformatted files
- [ ] No partially translated Lean definitions are emitted; unsupported constructs skip the whole function
- [ ] Every `Hiss.Prelude` operator cites its `docs/goose_spec.md` section
- [ ] Commits follow Conventional Commits (`feat:`, `fix:`, `refactor:`, `perf:`, `chore:`)
- [ ] SPDX Apache-2.0 and Copyright headers are present in any new files (`python tools/licensing.py --check`)

## How has this been tested?

Describe how you verified the changes work:

```bash
just test
just lean-test
```
