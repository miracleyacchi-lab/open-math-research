#!/usr/bin/env python3
"""Regenerate the frozen residue certificates outside the research repository.

Usage:
    python3 regenerate_certificates.py --out /new/external/directory

Requires Python 3.10 or newer and NumPy in that interpreter.

The package containing this script must retain the three sibling source
directories and REGENERATION_INPUTS.json. Frozen author and independent
checker files are copied without modification. Initial failed specializations
are regenerated and retained; their explicit corrections are separate files.
No historical exploratory runs, repository writes, or network calls are made.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import subprocess
import sys
import time
from typing import Any


PACKAGE = Path(__file__).resolve().parent
MANIFEST_NAME = "REGENERATION_INPUTS.json"
SIBLINGS = (
    "residue_receiver_continuation",
    "residue_pooling_continuation",
    "residue_literature_audit",
)

STEPS = (
    ("pooling_bases", "residue_pooling_continuation/verify_pooling_bases.py", 0),
    ("growth_bases_with_retained_failure", "residue_pooling_continuation/verify_growth_bases.py", 1),
    ("explicit_growth_correction", "residue_pooling_continuation/repair_dummy_frame_collision.py", 0),
    ("anchor_bases_with_retained_failures", "residue_receiver_continuation/verify_anchor_residue_bases.py", 0),
    ("explicit_anchor_corrections", "residue_receiver_continuation/repair_anchor_residue_factors.py", 0),
    ("independent_pooling_replay", "residue_literature_audit/check_pooling_minors.py", 0),
    ("independent_growth_and_anchor_replay", "residue_literature_audit/check_growth_and_anchor_certificates.py", 0),
)


class RegenerationError(RuntimeError):
    pass


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def relative_file(root: Path, name: str) -> Path:
    """Reject absolute names, traversal, and symlink escapes in manifests."""
    parts = PurePosixPath(name)
    if parts.is_absolute() or not parts.parts or any(p in (".", "..") for p in parts.parts):
        raise RegenerationError(f"Invalid package-relative path: {name!r}")
    result = root.joinpath(*parts.parts)
    try:
        result.resolve().relative_to(root.resolve())
    except ValueError as exc:
        raise RegenerationError(f"Path escapes its package: {name!r}") from exc
    return result


def repository_ancestor(path: Path) -> Path | None:
    """Recognize normal Git checkouts and linked worktrees without invoking Git."""
    for parent in (path, *path.parents):
        if (parent / ".git").exists():
            return parent
        if (parent / "HEAD").is_file() and (parent / "objects").is_dir() and (parent / "refs").is_dir():
            return parent
    return None


def validate_output(requested: Path) -> Path:
    expanded = requested.expanduser()
    if expanded.is_symlink():
        raise RegenerationError("The output directory itself must not be a symbolic link.")
    output = expanded.resolve()
    repository = repository_ancestor(output)
    if repository is not None:
        raise RegenerationError(f"Output must be outside every Git repository; found {repository}.")
    if output == PACKAGE:
        raise RegenerationError("The output must not be the source package directory.")
    for sibling in SIBLINGS:
        source = (PACKAGE / sibling).resolve()
        if output == source or source in output.parents:
            raise RegenerationError(f"Output must not be inside frozen source directory {source}.")
    if output.exists():
        if not output.is_dir():
            raise RegenerationError("The output path exists and is not a directory.")
        if any(output.iterdir()):
            raise RegenerationError("Refusing an existing nonempty output directory.")
    return output


def read_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def checked_bytes(path: Path, expected_hash: str, expected_size: int | None = None) -> bytes:
    raw = path.read_bytes()
    actual = digest(raw)
    if actual != expected_hash:
        raise RegenerationError(f"SHA-256 mismatch for {path}: {actual} != {expected_hash}")
    if expected_size is not None and len(raw) != expected_size:
        raise RegenerationError(f"Byte-count mismatch for {path}.")
    return raw


def preflight(manifest: dict[str, Any]) -> tuple[list[tuple[str, bytes]], str]:
    if manifest.get("schema_version") != 1:
        raise RegenerationError("Unsupported regeneration manifest schema.")
    sources = []
    seen = set()
    for record in manifest["frozen_sources"]:
        name = record["path"]
        if name in seen or PurePosixPath(name).parts[0] not in SIBLINGS:
            raise RegenerationError(f"Unexpected or duplicate frozen source: {name}")
        seen.add(name)
        path = relative_file(PACKAGE, name)
        sources.append((name, checked_bytes(path, record["sha256"], record["bytes"])))
    required = {script for _, script, _ in STEPS}
    required.update({
        "residue_receiver_continuation/verify_anchor4_bases.py",
        "residue_receiver_continuation/ANCHOR_CERTIFICATE_INDEX.json",
        "residue_pooling_continuation/GROWTH_ACCEPTED_INDEX.json",
    })
    if not required.issubset(seen):
        raise RegenerationError(f"Manifest omits required sources: {sorted(required-seen)}")
    probe = subprocess.run(
        [sys.executable, "-B", "-c", "import numpy; print(numpy.__version__)"],
        capture_output=True, text=True, check=False,
    )
    if probe.returncode != 0:
        raise RegenerationError("The chosen Python interpreter cannot import NumPy. Install NumPy before regenerating.\n" + probe.stderr)
    return sources, probe.stdout.strip()


def copy_sources(output: Path, sources: list[tuple[str, bytes]], manifest_raw: bytes) -> None:
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        raise RegenerationError("Output became nonempty after validation; refusing to overwrite it.")
    for sibling in SIBLINGS:
        (output / sibling).mkdir()
    (output / "logs").mkdir()
    for name, raw in sources:
        destination = relative_file(output, name)
        destination.parent.mkdir(parents=True, exist_ok=True)
        with destination.open("xb") as stream:
            stream.write(raw)
    with (output / MANIFEST_NAME).open("xb") as stream:
        stream.write(manifest_raw)


def run_step(output: Path, number: int, label: str, script_name: str,
             expected_return: int, report: dict[str, Any]) -> None:
    script = relative_file(output, script_name)
    log_name = f"logs/{number:02d}_{label}.log"
    log = relative_file(output, log_name)
    command = [sys.executable, "-B", str(script)]
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONUNBUFFERED"] = "1"
    env["PYTHONPATH"] = ""
    started = time.monotonic()
    print(f"[{number}/{len(STEPS)}] {label}", flush=True)
    with log.open("xb") as stream:
        completed = subprocess.run(command, cwd=script.parent, stdout=stream,
                                   stderr=subprocess.STDOUT, env=env, check=False)
    record = {
        "step": label, "script": script_name, "log": log_name,
        "expected_returncode": expected_return, "returncode": completed.returncode,
        "elapsed_seconds": round(time.monotonic() - started, 6),
        "status": "PASS" if completed.returncode == expected_return else "FAIL",
    }
    if expected_return == 1:
        record["returncode_note"] = "Exit 1 is expected only for the immutable initial growth run with its documented retained failure; exact generated hashes are checked before replay."
    report["steps"].append(record)
    if completed.returncode != expected_return:
        raise RegenerationError(f"Step {label} returned {completed.returncode}, expected {expected_return}. See {log}.")


def accepted_records(output: Path, manifest: dict[str, Any]) -> list[dict[str, str]]:
    anchor = read_json(relative_file(output, manifest["accepted_indices"]["anchor"]["path"]))
    growth = read_json(relative_file(output, manifest["accepted_indices"]["growth"]["path"]))
    records = []
    for item in anchor["selected"]:
        records.append({"family": "anchor", "path": "residue_receiver_continuation/" + item["path"], "sha256": item["sha256"]})
    for shape in growth["accepted_configurations"]:
        for item in shape["records"]:
            records.append({"family": "growth", "path": "residue_pooling_continuation/" + item["path"], "sha256": item["sha256"]})
    for item in manifest["pooling_certificates"]:
        records.append({"family": "pooling", "path": item["path"], "sha256": item["sha256"]})
    if len({item["path"] for item in records}) != len(records):
        raise RegenerationError("Duplicate accepted certificate path.")
    actual_counts = {family: sum(r["family"] == family for r in records) for family in ("anchor", "growth", "pooling")}
    if actual_counts != manifest["accepted_counts"]:
        raise RegenerationError(f"Accepted-index counts changed: {actual_counts}")
    return records


def check_generated(output: Path, manifest: dict[str, Any]) -> dict[str, Any]:
    records = accepted_records(output, manifest)
    for record in records:
        path = relative_file(output, record["path"])
        checked_bytes(path, record["sha256"])
        if read_json(path).get("status") != "PASS":
            raise RegenerationError(f"Accepted certificate is not PASS: {path}")
    for record in manifest["preserved_initial_failures"]:
        path = relative_file(output, record["path"])
        checked_bytes(path, record["sha256"])
        if read_json(path).get("status") != "RANK_DROP":
            raise RegenerationError(f"Initial rank-drop record changed: {path}")
    for record in manifest["generated_summaries"]:
        checked_bytes(relative_file(output, record["path"]), record["sha256"])
    return {
        "status": "PASS", "accepted_certificates_byte_identical": len(records),
        "accepted_counts": manifest["accepted_counts"],
        "initial_failures_byte_identical": len(manifest["preserved_initial_failures"]),
        "generated_summaries_byte_identical": len(manifest["generated_summaries"]),
        "certificate_files": records,
    }


def check_independent_reports(output: Path) -> list[dict[str, Any]]:
    expectations = (
        ("INDEPENDENT_POOLING_MINOR_CHECK.json", {"status": "PASS"}, 2),
        ("INDEPENDENT_GROWTH_CHECK.json", {"status": "PASS", "accepted_shapes": 12, "source_hashes_checked": 24, "independent_prime": 1009}, 12),
        ("INDEPENDENT_ANCHOR_CHECK.json", {"status": "PASS", "accepted_shapes": 54, "source_hashes_checked": 108, "independent_prime": 1009, "independently_recomputed_threshold_minors": 144}, 54),
    )
    result = []
    for name, expected, record_count in expectations:
        relative = "residue_literature_audit/" + name
        path = relative_file(output, relative)
        data = read_json(path)
        for key, value in expected.items():
            if data.get(key) != value:
                raise RegenerationError(f"Independent replay {name} has {key}={data.get(key)!r}, expected {value!r}.")
        if len(data.get("records", [])) != record_count:
            raise RegenerationError(f"Independent replay record count changed: {name}")
        result.append({"path": relative, "status": "PASS", "records": record_count,
                       "sha256_this_output_location": digest(path.read_bytes()),
                       "note": "Replay JSON contains the current absolute output paths; accepted certificate bytes, not old replay-report paths, are compared."})
    return result


def write_report(output: Path, report: dict[str, Any]) -> None:
    (output / "REGENERATION_REPORT.json").write_text(
        json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--out", type=Path, required=True,
                        help="new or empty directory outside every Git repository")
    args = parser.parse_args()
    try:
        output = validate_output(args.out)
        manifest_path = PACKAGE / MANIFEST_NAME
        manifest_raw = manifest_path.read_bytes()
        manifest = json.loads(manifest_raw)
        sources, numpy_version = preflight(manifest)
    except (OSError, ValueError, RegenerationError) as exc:
        parser.error(str(exc))
    report: dict[str, Any] = {
        "status": "RUNNING", "source_package": str(PACKAGE), "output_directory": str(output),
        "runner_sha256": digest(Path(__file__).read_bytes()),
        "input_manifest_sha256": digest(manifest_raw),
        "python_executable": sys.executable, "python_version": platform.python_version(),
        "numpy_version": numpy_version, "frozen_source_files_copied": len(sources),
        "steps": [],
        "scope": "Regeneration of the accepted finite theorem certificates and their retained initial failures, followed by independent saved-minor replays. Historical exploratory duplicates are intentionally excluded.",
    }
    prepared = False
    try:
        copy_sources(output, sources, manifest_raw)
        prepared = True
        write_report(output, report)
        for number, (label, script_name, expected_return) in enumerate(STEPS, 1):
            run_step(output, number, label, script_name, expected_return, report)
            if number == 5:
                report["before_independent_replay"] = check_generated(output, manifest)
                print("All 136 accepted certificate files and 16 retained failures match the pinned bytes.", flush=True)
            write_report(output, report)
        report["independent_replays"] = check_independent_reports(output)
        report["final_byte_comparison"] = check_generated(output, manifest)
        for record in manifest["frozen_sources"]:
            checked_bytes(relative_file(output, record["path"]), record["sha256"], record["bytes"])
            checked_bytes(relative_file(PACKAGE, record["path"]), record["sha256"], record["bytes"])
        report["frozen_sources_unchanged"] = True
        report["status"] = "PASS"
        write_report(output, report)
        print(json.dumps({"status": "PASS", "accepted_byte_matches": 136,
                          "retained_failure_byte_matches": 16,
                          "independent_anchor_minors": 144,
                          "report": str(output / "REGENERATION_REPORT.json")}), flush=True)
        return 0
    except (Exception, KeyboardInterrupt) as exc:
        report["status"] = "FAIL"
        report["error"] = f"{type(exc).__name__}: {exc}"
        if prepared:
            write_report(output, report)
        print(report["error"], file=sys.stderr, flush=True)
        if prepared:
            print(f"Partial files and logs retained in {output}", file=sys.stderr, flush=True)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
