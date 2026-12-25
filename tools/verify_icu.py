# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lemon4ksan

"""Generate or verify Lean 4 models from real goose-icu source files."""

from __future__ import annotations

import argparse
import difflib
import os
import subprocess
import sys
import tempfile
from pathlib import Path

TARGETS: list[tuple[str, str, str, list[str]]] = [
    ("kernel/utf8.goose", "HissIcuProofs.Gen.Utf8", "Utf8.lean", ["--follow-imports"]),
]


def find_hiss_bin(repo_root: Path) -> Path:
    exe_name = "hiss.exe" if os.name == "nt" else "hiss"
    bin_path = repo_root / "bin" / exe_name
    if not bin_path.is_file():
        raise FileNotFoundError(f"hiss CLI not found at {bin_path}; run `just build-cli` first")
    return bin_path


def run_target(
    hiss_bin: Path,
    icu_root: Path,
    rel_src: str,
    namespace: str,
    out_path: Path,
    extra_args: list[str],
) -> None:
    src_path = (icu_root / rel_src).resolve()
    cmd = [
        str(hiss_bin),
        "lean",
        str(src_path),
        "--namespace",
        namespace,
        "--strict",
        "-o",
        str(out_path),
    ]
    if "--follow-imports" in extra_args:
        cmd.extend(["--root", str(icu_root.resolve())])
    cmd.extend(extra_args)
    res = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8")
    if res.returncode != 0:
        raise RuntimeError(f"hiss failed for {rel_src} (exit {res.returncode}):\n{res.stderr}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Translate selected goose-icu files with hiss")
    parser.add_argument(
        "--icu-root",
        default=os.environ.get("ICU_ROOT", r"D:\GooseProjects\goose-icu"),
        help="Path to the goose-icu repository checkout",
    )
    parser.add_argument("--check", action="store_true", help="Fail if committed files differ")
    parser.add_argument(
        "--allow-missing-icu",
        action="store_true",
        help="Exit 0 with a message when --icu-root / ICU_ROOT does not exist",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    icu_root = Path(args.icu_root)
    if not icu_root.is_dir():
        if args.allow_missing_icu:
            print(f"Skipping goose-icu verification: {icu_root} not found")
            return 0
        print(
            f"error: goose-icu checkout not found at {icu_root}; "
            "set ICU_ROOT, pass --icu-root, or pass --allow-missing-icu to skip",
            file=sys.stderr,
        )
        return 1

    hiss_bin = find_hiss_bin(repo_root)
    gen_dir = repo_root / "lean" / "HissIcuProofs" / "Gen"
    gen_dir.mkdir(parents=True, exist_ok=True)

    if args.check:
        mismatches = 0
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            for rel_src, ns, out_name, extra in TARGETS:
                expected_path = gen_dir / out_name
                actual_path = tmp_dir / out_name
                run_target(hiss_bin, icu_root, rel_src, ns, actual_path, extra)
                if not expected_path.is_file():
                    print(f"MISSING GENERATED: {expected_path.relative_to(repo_root)}")
                    mismatches += 1
                    continue
                exp_bytes = expected_path.read_bytes()
                act_bytes = actual_path.read_bytes()
                if exp_bytes != act_bytes:
                    diff = difflib.unified_diff(
                        exp_bytes.decode("utf-8", errors="replace").splitlines(keepends=True),
                        act_bytes.decode("utf-8", errors="replace").splitlines(keepends=True),
                        fromfile=str(expected_path.relative_to(repo_root)),
                        tofile=f"generated/{out_name}",
                    )
                    sys.stdout.writelines(diff)
                    mismatches += 1
        return 1 if mismatches else 0

    for rel_src, ns, out_name, extra in TARGETS:
        out_path = gen_dir / out_name
        run_target(hiss_bin, icu_root, rel_src, ns, out_path, extra)
        print(f"Generated {out_path.relative_to(repo_root)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
