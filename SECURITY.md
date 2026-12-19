# Security policy

## Supported versions

`hiss` is in alpha (`0.x`). Security fixes apply only to the `main` branch and
the latest tagged release in `version.txt`.

## Reporting a vulnerability

Do not open public GitHub issues or pull requests for suspected vulnerabilities.
Report security bugs through [GitHub Private Vulnerability
Reporting](https://github.com/Lemon4ksan/hiss/security/advisories/new).

Include these details in your report:

- Affected subsystem and source file path (for example, `frontend/parser.goose`,
  `sema/aborts.goose`, or `emit/lean.goose`).
- A minimal `.goose` reproduction input.
- Impact class: crash, hang/infinite loop in parser or analyzer, unsound Lean
  emission, or unintended Lean elaboration behavior.

Reports receive an initial triage response within 7 days.

## Scope

The security boundary covers untrusted `.goose` source inputs and the Lean 4
files generated from them:

- Bounded, fail-safe parsing and analysis of arbitrary `.goose` files in
  `frontend/` and `sema/` without panics, unbounded recursion, or memory
  corruption.
- Generated Lean files must remain pure definitions referencing only `Hiss`
  (`lean/Hiss/Prelude.lean`) and Lean core. `hiss` must never emit Lean
  metaprogramming, macros, `#eval`, `unsafe`, or `IO` commands from user input.
- Name mangling (`«...»`) and comment escaping must prevent identifier or
  comment injection into generated `.lean` output.
- Soundness bugs where generated Lean code silently disagrees with Goose
  release-build semantics (`docs/goose_spec.md` §6.2) are treated as high
  severity bugs.
