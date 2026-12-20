# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lemon4ksan

"""Generate or verify Lean 4 models from real anser browser source files."""

from __future__ import annotations

import argparse
import difflib
import os
import subprocess
import sys
import tempfile
from pathlib import Path

TARGETS: list[tuple[str, str, str, list[str]]] = [
    ("dom/utf8.goose", "HissAnserProofs.Gen.Utf8", "Utf8.lean", []),
    (
        "selector/parser.goose",
        "HissAnserProofs.Gen.SelectorParser",
        "SelectorParser.lean",
        ["--follow-imports", "--fn", "spec_*,sel_is_ident_*,sel_hex_val"],
    ),
    (
        "selector/matcher.goose",
        "HissAnserProofs.Gen.SelectorMatcher",
        "SelectorMatcher.lean",
        ["--fn", "sel_matches_an_plus_b"],
    ),
    (
        "css/rule_index.goose",
        "HissAnserProofs.Gen.Cascade",
        "Cascade.lean",
        ["--follow-imports", "--fn", "css_bloom_bits,fnv1a_ascii_lower,matched_decl_lt,calc_cascade_band"],
    ),
    (
        "storage/wal.goose",
        "HissAnserProofs.Gen.Wal",
        "Wal.lean",
        ["--fn", "wal_put_u32_le,wal_put_i64_le,decode_u32_le,decode_i64_le,wal_crc32"],
    ),
    (
        "dom/policy.goose",
        "HissAnserProofs.Gen.Policy",
        "Policy.lean",
        ["--fn", "policy_is_valid_*,policy_validate_*"],
    ),
]


def find_hiss_bin(repo_root: Path) -> Path:
    exe_name = "hiss.exe" if os.name == "nt" else "hiss"
    bin_path = repo_root / "bin" / exe_name
    if not bin_path.is_file():
        raise FileNotFoundError(f"hiss CLI not found at {bin_path}; run `just build-cli` first")
    return bin_path


def run_target(
    hiss_bin: Path,
    anser_root: Path,
    rel_src: str,
    namespace: str,
    out_path: Path,
    extra_args: list[str],
) -> None:
    src_path = (anser_root / rel_src).resolve()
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
        cmd.extend(["--root", str(anser_root.resolve())])
    cmd.extend(extra_args)
    res = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8")
    if res.returncode != 0:
        raise RuntimeError(f"hiss failed for {rel_src} (exit {res.returncode}):\n{res.stderr}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Translate selected anser core files with hiss")
    parser.add_argument(
        "--anser-root",
        default=os.environ.get("ANSER_ROOT", r"C:\dev\workspaces\anser"),
        help="Path to the anser repository checkout",
    )
    parser.add_argument("--check", action="store_true", help="Fail if committed files differ")
    parser.add_argument(
        "--allow-missing-anser",
        action="store_true",
        help="Exit 0 with a message when --anser-root / ANSER_ROOT does not exist",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    anser_root = Path(args.anser_root)
    if not anser_root.is_dir():
        if args.allow_missing_anser:
            print(f"Skipping anser verification: {anser_root} not found")
            return 0
        print(
            f"error: anser checkout not found at {anser_root}; "
            "set ANSER_ROOT, pass --anser-root, or pass --allow-missing-anser to skip",
            file=sys.stderr,
        )
        return 1

    hiss_bin = find_hiss_bin(repo_root)
    gen_dir = repo_root / "lean" / "HissAnserProofs" / "Gen"
    gen_dir.mkdir(parents=True, exist_ok=True)

    if args.check:
        mismatches = 0
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            for rel_src, ns, out_name, extra in TARGETS:
                expected_path = gen_dir / out_name
                actual_path = tmp_dir / out_name
                run_target(hiss_bin, anser_root, rel_src, ns, actual_path, extra)
                if not expected_path.is_file():
                    print(f"MISSING GENERATED: {expected_path.relative_to(repo_root)}")
                    mismatches += 1
                    continue
                exp = expected_path.read_text(encoding="utf-8")
                act = actual_path.read_text(encoding="utf-8")
                if exp != act:
                    diff = difflib.unified_diff(
                        exp.splitlines(keepends=True),
                        act.splitlines(keepends=True),
                        fromfile=str(expected_path.relative_to(repo_root)),
                        tofile=f"generated/{out_name}",
                    )
                    sys.stdout.writelines(diff)
                    mismatches += 1
        return 1 if mismatches else 0

    for rel_src, ns, out_name, extra in TARGETS:
        out_path = gen_dir / out_name
        run_target(hiss_bin, anser_root, rel_src, ns, out_path, extra)
        print(f"Generated {out_path.relative_to(repo_root)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
