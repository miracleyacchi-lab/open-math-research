#!/usr/bin/env python3
"""Check the exact active Lean project before publishing a research commit.

The default command is read-only and needs only Python.  --sync-imports adds
missing active imports locally; it never removes imports or changes proofs.
--build additionally runs the same warning-strict Lake build used by CI.
Neither a preflight pass nor a build replaces the CI kernel and axiom checks.
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


TOOLCHAIN = "leanprover/lean4:v4.33.1"
PINS = {
    "formal_conjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
}
IMPORT = re.compile(r"^import\s+(ResearchVerification(?:\.[A-Za-z_][A-Za-z0-9_]*)+)\s*$")


class PreflightError(Exception):
    """An actionable failure in the committed verification inputs."""


def check_pins(root: Path) -> None:
    actual = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    if actual != TOOLCHAIN:
        raise PreflightError(f"lean-toolchain: expected {TOOLCHAIN}, found {actual!r}")
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = manifest["packages"]
    names = [package["name"] for package in packages]
    if len(names) != len(set(names)):
        raise PreflightError("lake-manifest.json contains duplicate package names")
    by_name = {package["name"]: package for package in packages}
    for name, expected in PINS.items():
        actual = by_name.get(name, {}).get("rev")
        if actual != expected:
            raise PreflightError(f"{name}: expected revision {expected}, found {actual!r}")


def active_modules(root: Path) -> dict[str, Path]:
    files = sorted((root / "ResearchVerification").rglob("*.lean"))
    if not files:
        raise PreflightError("No active Lean verification modules")
    return {".".join(path.relative_to(root).with_suffix("").parts): path for path in files}


def root_imports(source: str) -> list[str]:
    """Read the root's deliberately simple one-import-per-line manifest."""
    imports = []
    for line_number, line in enumerate(source.splitlines(), 1):
        line = line.split("--", 1)[0].strip()
        if not line:
            continue
        match = IMPORT.fullmatch(line)
        if match is None:
            raise PreflightError(
                f"ResearchVerification.lean:{line_number}: expected one active import per line"
            )
        imports.append(match.group(1))
    duplicates = sorted(module for module, count in Counter(imports).items() if count > 1)
    if duplicates:
        raise PreflightError("Duplicate active root imports: " + ", ".join(duplicates))
    return imports


def check_project(root: Path, sync_imports: bool = False) -> dict:
    check_pins(root)
    active = active_modules(root)
    entrypoint = root / "ResearchVerification.lean"
    source = entrypoint.read_text(encoding="utf-8")
    imported = set(root_imports(source))
    stale = sorted(imported - active.keys())
    if stale:
        raise PreflightError("Root imports missing source files: " + ", ".join(stale))
    missing = sorted(active.keys() - imported)
    if missing and not sync_imports:
        raise PreflightError(
            "Missing active root imports: " + ", ".join(missing)
            + "\nRun python3 scripts/lean_preflight.py --sync-imports, then commit "
            "the new modules and ResearchVerification.lean together."
        )
    if missing:
        updated = source.rstrip() + "\n" + "".join(f"import {module}\n" for module in missing)
        # A temporary sibling + replace keeps the manifest complete for readers.
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=root,
                                         prefix=".lean-imports-", delete=False) as handle:
            temporary = Path(handle.name)
            handle.write(updated)
        try:
            if entrypoint.read_text(encoding="utf-8") != source:
                raise PreflightError("The root changed during synchronization; rerun preflight")
            temporary.chmod(entrypoint.stat().st_mode & 0o777)
            temporary.replace(entrypoint)
        finally:
            temporary.unlink(missing_ok=True)
    inputs = [root / name for name in (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "ResearchVerification.lean"
    )] + list(active.values())
    digest = hashlib.sha256()
    for path in sorted(inputs):
        digest.update(path.relative_to(root).as_posix().encode("utf-8") + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return {
        "toolchain": TOOLCHAIN,
        "dependency_revisions": PINS,
        "active_module_count": len(active),
        "added_imports": missing if sync_imports else [],
        "verification_input_sha256": digest.hexdigest(),
        "scope": "static project checks only; Lean build, kernel and axiom audit remain required",
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--sync-imports", action="store_true", help="add missing root imports locally")
    parser.add_argument("--build", action="store_true", help="also run lake build --wfail")
    parser.add_argument("--json", action="store_true", help="write the static check result as JSON")
    args = parser.parse_args()
    root = args.root.resolve()
    try:
        report = check_project(root, sync_imports=args.sync_imports)
        if args.json:
            print(json.dumps(report, indent=2))
        else:
            print(f"Preflight passed: {report['active_module_count']} active modules; {TOOLCHAIN}")
            print(f"Verification input SHA-256: {report['verification_input_sha256']}")
            if report["added_imports"]:
                print("Added root imports: " + ", ".join(report["added_imports"]))
            print(report["scope"])
        if args.build:
            if shutil.which("lake") is None:
                raise PreflightError("lake is unavailable; static checks passed, Lean has NOT been verified")
            environment = os.environ.copy()
            environment.setdefault("LEAN_NUM_THREADS", "1")
            subprocess.run(["lake", "build", "--wfail"], cwd=root, env=environment, check=True)
        return 0
    except (PreflightError, OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"Lean preflight failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
