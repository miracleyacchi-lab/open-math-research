#!/usr/bin/env python3
"""Recover only bounded, explicitly pinned legacy Lean sources. Dry run by default."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess

MAX_FILES = 150
MAX_BYTES = 12 * 1024 * 1024
MAX_FILE_BYTES = 2 * 1024 * 1024
ENV = {**os.environ, "GIT_NO_LAZY_FETCH": "1", "GIT_TERMINAL_PROMPT": "0"}

def git(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], env=ENV,
                          check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout


def safe_relative(s):
    if not re.fullmatch(r"[A-Za-z0-9_. /-]+", s):
        raise ValueError(f"Unsupported path: {s!r}")
    p = PurePosixPath(s)
    if p.is_absolute() or any(x in ("", ".", "..") for x in s.split("/")):
        raise ValueError(f"Unsafe relative path: {s!r}")
    return p


def blob_sha(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def collect(old, new, plan):
    selected, missing = [], []
    for group in plan["groups"]:
        problem, label = group["problem"], group["label"]
        if problem not in ("Friedland", "Erdos1052") or not re.fullmatch(r"[A-Za-z0-9_-]+", label):
            raise ValueError("Invalid destination group")
        source = safe_relative(group["path"])
        if source.parts[0] not in ("diagnostics", "reductions"):
            raise ValueError("Source outside approved research directories")
        ref = group["ref"]
        if not re.fullmatch(r"[0-9a-f]{40}|refs/remotes/origin/[A-Za-z0-9_./-]+", ref):
            raise ValueError("Invalid source ref")
        try:
            commit = git(old, "rev-parse", "--verify", ref + "^{commit}").decode().strip()
            raw = git(old, "ls-tree", "-r", "-l", "-z", commit, "--", str(source))
        except subprocess.CalledProcessError:
            missing.append({"group": label, "ref": ref, "path": str(source), "reason": "local commit/tree unavailable"})
            continue
        entries = []
        for line in raw.split(b"\0"):
            if not line:
                continue
            meta, rawpath = line.split(b"\t", 1)
            mode, kind, sha, size = meta.decode().split()
            path = rawpath.decode("utf-8")
            if not path.endswith(".lean"):
                continue
            rel = safe_relative(path)
            if rel != source and source not in rel.parents:
                raise ValueError("Unexpected path outside requested scope")
            if mode not in ("100644", "100755") or kind != "blob":
                raise ValueError("Not a regular Lean source blob")
            size = int(size)
            if size > MAX_FILE_BYTES:
                raise ValueError(f"Per-file limit exceeded: {path}")
            suffix = rel.name if rel == source else str(rel.relative_to(source))
            dest = f"{problem}/Lean/legacy/{label}/{suffix}"
            entries.append({"group": label, "commit": commit, "source": path,
                            "blob": sha, "bytes": size, "destination": dest})
        if len(entries) != group["count"]:
            missing.append({"group": label, "ref": ref, "path": str(source),
                            "reason": f"expected {group['count']} Lean files, found {len(entries)}"})
            continue
        selected.extend(entries)
        if len(selected) > MAX_FILES or sum(x["bytes"] for x in selected) > MAX_BYTES:
            raise ValueError("Global size/file cap exceeded; no files written")
    if len({x["destination"] for x in selected}) != len(selected):
        raise ValueError("Duplicate destination")
    return selected, missing


def checked_destination(root, rel):
    target = root / safe_relative(rel)
    if root not in target.resolve().parents or any(p.is_symlink() for p in [target, *target.parents] if p != root):
        raise ValueError(f"Unsafe destination: {rel}")
    return target


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--old", type=Path, required=True)
    parser.add_argument("--new", type=Path, default=Path("."))
    parser.add_argument("--plan", type=Path)
    parser.add_argument("--apply", action="store_true")
    parser.add_argument("--stage", action="store_true")
    args = parser.parse_args()
    if args.stage and not args.apply:
        parser.error("--stage requires --apply")
    old, new = args.old.resolve(), args.new.resolve()
    if old == new:
        parser.error("Source and destination must differ")
    for repo in (old, new):
        git(repo, "rev-parse", "--is-inside-work-tree")
    if args.stage and git(new, "diff", "--cached", "--name-only", "-z"):
        raise ValueError("Index already contains staged changes; inspect before continuing")
    plan = json.loads((args.plan or new / "migration/LEGACY_PLAN.json").read_text(encoding="utf-8"))
    entries, missing = collect(old, new, plan)
    print(json.dumps({"files": len(entries), "bytes": sum(x["bytes"] for x in entries), "missing": missing}, indent=2))
    if not entries:
        print("NO_SOURCES_SELECTED; nothing written")
        return
    pending = []
    for entry in entries:
        data = git(old, "cat-file", "blob", entry["blob"])
        if len(data) != entry["bytes"] or blob_sha(data) != entry["blob"]:
            raise ValueError("Source blob mismatch")
        target = checked_destination(new, entry["destination"])
        if target.exists() and (not target.is_file() or target.read_bytes() != data):
            raise ValueError(f"Destination conflict: {entry['destination']}")
        pending.append((entry["destination"], target, data))
    manifest = (json.dumps({"status": "archived, not verified by this migration", "files": entries,
                            "missing": missing}, indent=2, sort_keys=True) + "\n").encode()
    name = "migration/legacy-lean-" + hashlib.sha256(manifest).hexdigest()[:16] + ".json"
    target = checked_destination(new, name)
    if target.exists() and target.read_bytes() != manifest:
        raise ValueError("Manifest conflict")
    pending.append((name, target, manifest))
    if not args.apply:
        print("DRY_RUN_OK; all selected blobs and destination conflicts checked; nothing written")
        return
    for _, target, data in pending:
        if not target.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as f:
                f.write(data)
    if args.stage:
        paths = [rel for rel, _, _ in pending]
        git(new, "-c", "core.autocrlf=false", "add", "--", *paths)
        actual = {}
        for line in git(new, "ls-files", "--stage", "-z", "--", *paths).split(b"\0"):
            if line:
                meta, path = line.split(b"\t", 1)
                mode, sha, stage = meta.decode().split()
                if stage != "0":
                    raise ValueError("Index conflict")
                actual[path.decode("utf-8")] = sha
        if actual != {rel: blob_sha(data) for rel, _, data in pending}:
            raise ValueError("Staged blob mismatch; do not commit")
        print(git(new, "diff", "--cached", "--stat").decode(errors="replace"))
    print("ARCHIVE_MIGRATION_COMPLETE" if not missing else "ARCHIVE_MIGRATION_PARTIAL")
    print(name)


if __name__ == "__main__":
    main()
