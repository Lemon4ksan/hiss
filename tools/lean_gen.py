# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lemon4ksan

"""Regenerate or check golden Lean fixture outputs under lean/HissTests/Gen/."""

from __future__ import annotations

import argparse
import difflib
import os
import subprocess
import sys
import tempfile
from pathlib import Path


def to_pascal_case(stem: str) -> str:
    parts = [p for p in stem.replace("-", "_").split("_") if p]
    return "".join(p[:1].upper() + p[1:] for p in parts)


STRICT_FIXTURES = {"hex.goose"}


def find_hiss_bin(repo_root: Path, explicit: str | None = None) -> Path:
    if explicit:
        bin_path = Path(explicit)
        if not bin_path.is_file():
            raise FileNotFoundError(f"--hiss-bin not found at {bin_path}")
        return bin_path
    exe_name = "hiss.exe" if os.name == "nt" else "hiss"
    bin_path = repo_root / "bin" / exe_name
    if not bin_path.is_file():
        raise FileNotFoundError(f"hiss CLI not found at {bin_path}; run `just build-cli` first")
    return bin_path


def run_hiss(hiss_bin: Path, repo_root: Path, fixture: Path, out_path: Path, ns: str) -> None:
    rel_fixture = fixture.relative_to(repo_root).as_posix()
    cmd = [str(hiss_bin), "lean", rel_fixture, "--namespace", ns]
    if fixture.name in STRICT_FIXTURES:
        cmd.append("--strict")
    cmd.extend(["-o", str(out_path)])
    res = subprocess.run(cmd, cwd=str(repo_root), capture_output=True, text=True, encoding="utf-8")
    if res.returncode != 0:
        raise RuntimeError(f"hiss failed for {rel_fixture} (exit {res.returncode}):\n{res.stderr}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate golden Lean files from tests/fixtures/")
    parser.add_argument("--check", action="store_true", help="Fail if committed files differ")
    parser.add_argument(
        "--hiss-bin",
        default=None,
        help="Path to hiss CLI binary (defaults to bin/hiss.exe or bin/hiss)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    hiss_bin = find_hiss_bin(repo_root, args.hiss_bin)
    fixtures_dir = repo_root / "tests" / "fixtures"
    gen_dir = repo_root / "lean" / "HissTests" / "Gen"
    fixtures = sorted(fixtures_dir.glob("*.goose"))
    if not fixtures:
        print("No fixtures found under tests/fixtures/.", file=sys.stderr)
        return 1

    gen_dir.mkdir(parents=True, exist_ok=True)
    if args.check:
        mismatches = 0
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            for fixture in fixtures:
                mod = to_pascal_case(fixture.stem)
                ns = f"HissTests.Gen.{mod}"
                expected_path = gen_dir / f"{mod}.lean"
                actual_path = tmp_dir / f"{mod}.lean"
                run_hiss(hiss_bin, repo_root, fixture, actual_path, ns)
                if not expected_path.is_file():
                    print(f"MISSING GOLDEN: {expected_path.relative_to(repo_root)}")
                    mismatches += 1
                    continue
                exp_bytes = expected_path.read_bytes()
                act_bytes = actual_path.read_bytes()
                if exp_bytes != act_bytes:
                    diff = difflib.unified_diff(
                        exp_bytes.decode("utf-8", errors="replace").splitlines(keepends=True),
                        act_bytes.decode("utf-8", errors="replace").splitlines(keepends=True),
                        fromfile=str(expected_path.relative_to(repo_root)),
                        tofile=f"generated/{mod}.lean",
                    )
                    sys.stdout.writelines(diff)
                    mismatches += 1
        return 1 if mismatches else 0

    for fixture in fixtures:
        mod = to_pascal_case(fixture.stem)
        ns = f"HissTests.Gen.{mod}"
        out_path = gen_dir / f"{mod}.lean"
        run_hiss(hiss_bin, repo_root, fixture, out_path, ns)
        print(f"Generated {out_path.relative_to(repo_root)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
