#!/usr/bin/env python3
"""Offline, bounded preservation of selected Git history above explicit boundaries.

No fetch, clone, push, checkout, or transport is used. Inventory follows raw
commit parents, deliberately ignoring the source repository's shallow markers.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


SHA = re.compile(r"[0-9a-f]{40}\Z")
FORMAT = "lefttosolve-history-bundle-v1"
DEFAULT_LIMITS = {"max_commits": 20000, "max_objects": 250000,
                  "max_archive_bytes": 512 * 1024 * 1024,
                  "max_base_bytes": 1024 * 1024 * 1024}
METADATA_LIMIT = 16 * 1024 * 1024
TOTAL_METADATA_LIMIT = 256 * 1024 * 1024


class Stop(RuntimeError):
    pass


def environment(alternates=()):
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1",
               GIT_OPTIONAL_LOCKS="0", GIT_TERMINAL_PROMPT="0",
               GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
               GIT_NO_REPLACE_OBJECTS="1", GIT_CONFIG_COUNT="0")
    if alternates:
        if any(os.pathsep in str(p) or "\n" in str(p) for p in alternates):
            raise Stop("Unsupported alternate path")
        env["GIT_ALTERNATE_OBJECT_DIRECTORIES"] = os.pathsep.join(map(str, alternates))
    return env


def run(command, *, data=None, stdin=None, stdout=None, alternates=(), timeout=180):
    try:
        result = subprocess.run(command, input=data, stdin=stdin,
                                stdout=subprocess.PIPE if stdout is None else stdout,
                                stderr=subprocess.PIPE, env=environment(alternates),
                                timeout=timeout, check=False)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise Stop(f"Local command failed: {type(exc).__name__}; no retry") from exc
    if result.returncode:
        message = result.stderr.decode("utf-8", "replace")[-2000:]
        raise Stop(f"Local Git exit {result.returncode}: {message}")
    return result.stdout if stdout is None else b""


def git(git_dir, *args, **kwargs):
    return run(["git", "--no-replace-objects", "--git-dir=" + str(git_dir), *args], **kwargs)


def repository(path):
    value = run(["git", "-C", str(Path(path).resolve()), "rev-parse", "--absolute-git-dir"])
    result = Path(value.decode().strip()).resolve()
    if git(result, "rev-parse", "--show-object-format").strip() != b"sha1":
        raise Stop("Only SHA-1 Git repositories are supported")
    return result


def object_directories(repos):
    return [Path(git(repository(p), "rev-parse", "--path-format=absolute", "--git-path", "objects").decode().strip()).resolve()
            for p in repos]


def sha256_file(path):
    value = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def load_json(path):
    path = Path(path)
    if path.stat().st_size > 8 * 1024 * 1024:
        raise Stop("JSON input exceeds 8 MiB")
    return json.loads(path.read_text(encoding="utf-8"))


def selection(value):
    if not isinstance(value, dict) or value.get("schema") != 1:
        raise Stop("Selection requires schema 1")
    tips, boundaries = value.get("tips"), value.get("prerequisites")
    if not isinstance(tips, list) or not 1 <= len(tips) <= 256:
        raise Stop("Selection needs 1..256 explicit tips")
    if not isinstance(boundaries, list) or not 1 <= len(boundaries) <= 256:
        raise Stop("Selection needs 1..256 explicit prerequisite boundaries")
    if any(not isinstance(s, str) or not SHA.fullmatch(s) for s in boundaries):
        raise Stop("Invalid prerequisite SHA")
    if len(set(boundaries)) != len(boundaries):
        raise Stop("Duplicate prerequisite")
    refs = set()
    normalized = []
    for tip in tips:
        if not isinstance(tip, dict):
            raise Stop("Invalid tip")
        ref, commit = tip.get("ref"), tip.get("commit")
        if not isinstance(ref, str) or not ref.startswith("refs/heads/"):
            raise Stop("Tip names must be fully qualified refs/heads/ refs")
        run(["git", "check-ref-format", ref])
        if ref in refs or not isinstance(commit, str) or not SHA.fullmatch(commit):
            raise Stop("Duplicate ref or invalid tip commit")
        if commit in boundaries:
            raise Stop("A selected tip is itself a prerequisite; no unique history")
        refs.add(ref)
        normalized.append({"ref": ref, "commit": commit})
    return {"schema": 1, "tips": sorted(normalized, key=lambda x: x["ref"]),
            "prerequisites": sorted(boundaries)}


class Batch:
    """Read only commit/tree bytes; never request blob bodies during inventory."""
    def __init__(self, repo, alternates):
        self.bytes_read = 0
        self.process = subprocess.Popen(
            ["git", "--no-replace-objects", "--git-dir=" + str(repo), "cat-file", "--batch"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            env=environment(alternates))

    def read(self, oid, expected):
        try:
            self.process.stdin.write((oid + "\n").encode())
            self.process.stdin.flush()
            header = self.process.stdout.readline().decode().strip().split()
            if header == [oid, "missing"]:
                return None
            if len(header) != 3 or header[:2] != [oid, expected]:
                raise Stop(f"Unexpected metadata object {oid}: {header}")
            size = int(header[2])
            if not 0 <= size <= METADATA_LIMIT:
                raise Stop(f"Metadata object exceeds limit: {oid}")
            self.bytes_read += size
            if self.bytes_read > TOTAL_METADATA_LIMIT:
                raise Stop("Total metadata-byte limit exceeded")
            data = self.process.stdout.read(size)
            if len(data) != size or self.process.stdout.read(1) != b"\n":
                raise Stop("Incomplete local object read")
            actual = hashlib.sha1(expected.encode() + b" " + str(size).encode() + b"\0" + data).hexdigest()
            if actual != oid:
                raise Stop(f"Corrupt metadata object: {oid}")
            return data
        except (BrokenPipeError, OSError, ValueError) as exc:
            raise Stop("Local metadata reader failed") from exc

    def close(self):
        self.process.stdin.close()
        self.process.stdout.close()
        try:
            self.process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()


class Inspector:
    def __init__(self, repo, alternates, limits):
        self.repo, self.alternates, self.limits = repo, alternates, limits
        self.batch = Batch(repo, alternates)
        self.types, self.commits, self.trees = {}, {}, {}

    def register(self, oid, kind):
        if oid in self.types and self.types[oid] != kind:
            raise Stop("Object used with incompatible types")
        self.types[oid] = kind
        if len(self.types) > self.limits["max_objects"]:
            raise Stop("Object-count limit exceeded")

    def commit(self, oid):
        self.register(oid, "commit")
        if oid in self.commits:
            return self.commits[oid]
        if len(self.commits) >= self.limits["max_commits"]:
            raise Stop("Commit-count limit exceeded")
        data = self.batch.read(oid, "commit")
        if data is None:
            self.commits[oid] = None
            return None
        headers = data.split(b"\n\n", 1)[0].splitlines()
        trees = [line[5:].decode("ascii") for line in headers if line.startswith(b"tree ")]
        parents = [line[7:].decode("ascii") for line in headers if line.startswith(b"parent ")]
        if len(trees) != 1 or any(not SHA.fullmatch(x) for x in trees + parents):
            raise Stop(f"Invalid commit headers: {oid}")
        self.commits[oid] = {"tree": trees[0], "parents": parents}
        return self.commits[oid]

    def tree(self, oid):
        self.register(oid, "tree")
        if oid in self.trees:
            return self.trees[oid]
        data = self.batch.read(oid, "tree")
        if data is None:
            self.trees[oid] = None
            return None
        entries, pos = [], 0
        while pos < len(data):
            space, zero = data.find(b" ", pos), data.find(b"\0", pos)
            if space < pos or zero <= space or zero + 21 > len(data):
                raise Stop(f"Invalid tree encoding: {oid}")
            mode, name = data[pos:space], data[space + 1:zero]
            child = data[zero + 1:zero + 21].hex()
            if not name or name in (b".", b"..") or b"/" in name:
                raise Stop("Unsafe tree entry")
            if mode in (b"40000", b"040000"):
                kind, mode = "tree", b"040000"
            elif mode in (b"100644", b"100755", b"120000"):
                kind = "blob"
            elif mode == b"160000":
                raise Stop("Gitlinks require a separate submodule preservation plan")
            else:
                raise Stop(f"Unsupported file mode: {mode!r}")
            self.register(child, kind)
            entries.append((mode, name, child, kind))
            pos = zero + 21
        self.trees[oid] = entries
        return entries

    def closure(self, roots):
        objects, stack = set(), list(roots)
        while stack:
            oid = stack.pop()
            if oid in objects:
                continue
            objects.add(oid)
            entries = self.tree(oid)
            if entries is None:
                continue
            for mode, name, child, kind in entries:
                if kind == "tree":
                    stack.append(child)
                else:
                    objects.add(child)
        return objects

    def snapshot(self, root):
        digest, count, stack = hashlib.sha256(), 0, [(root, b"", 0)]
        while stack:
            oid, prefix, depth = stack.pop()
            if depth == -1:
                mode, path, child = prefix
                digest.update(mode + b" " + child.encode() + b"\t" + path + b"\0")
                count += 1
                continue
            if depth > 256:
                raise Stop("Tree-depth limit exceeded")
            entries = self.trees.get(oid)
            if entries is None:
                return {"tree": root, "files": None, "paths_sha256": None}
            # Stack leaves as well as subtrees to retain the exact Git traversal order.
            for mode, name, child, kind in reversed(entries):
                path = prefix + name
                if kind == "blob":
                    stack.append((None, (mode, path, child), -1))
                else:
                    stack.append((child, path + b"/", depth + 1))
        return {"tree": root, "files": count, "paths_sha256": digest.hexdigest()}


def object_sizes(repo, alternates, expected):
    if not expected:
        return {}, []
    raw = git(repo, "cat-file", "--batch-check=%(objectname) %(objecttype) %(objectsize)",
              data=("\n".join(sorted(expected)) + "\n").encode(), alternates=alternates)
    found, missing = {}, []
    lines = raw.decode().splitlines()
    if len(lines) != len(expected):
        raise Stop("Incomplete object-size inventory")
    for oid, line in zip(sorted(expected), lines):
        fields = line.split()
        if fields == [oid, "missing"]:
            missing.append(oid)
        elif len(fields) == 3 and fields[:2] == [oid, expected[oid]] and fields[2].isdigit():
            found[oid] = (fields[1], int(fields[2]))
        else:
            raise Stop("Object type/size inventory mismatch")
    return found, missing


def object_summary(ids, sizes):
    digest = hashlib.sha256()
    for oid in sorted(ids):
        kind, size = sizes.get(oid, ("missing", -1))
        digest.update(f"{oid} {kind} {size}\n".encode())
    return {"count": len(ids), "bytes": sum(sizes[x][1] for x in ids if x in sizes),
            "inventory_sha256": digest.hexdigest()}


def inspect(repo, alternates, selected, limits):
    reader = Inspector(repo, alternates, limits)
    boundaries = set(selected["prerequisites"])
    reached, above, issues = set(), set(), []
    try:
        bases = {oid: reader.commit(oid) for oid in sorted(boundaries)}
        stack = [t["commit"] for t in selected["tips"]]
        while stack:
            oid = stack.pop()
            if oid in boundaries:
                reached.add(oid)
                continue
            if oid in above:
                continue
            above.add(oid)
            commit = reader.commit(oid)
            if commit is None:
                issues.append({"kind": "missing_commit", "commit": oid})
            elif not commit["parents"]:
                issues.append({"kind": "unexpected_root", "commit": oid})
            else:
                stack.extend(commit["parents"])
        for oid in sorted(boundaries - reached):
            issues.append({"kind": "unreached_prerequisite", "commit": oid})
        base_objects = boundaries | reader.closure(x["tree"] for x in bases.values() if x)
        history_objects = above | reader.closure(reader.commits[x]["tree"] for x in above if reader.commits[x])
        archive_objects = history_objects - base_objects
        tips = []
        for tip in selected["tips"]:
            commit = reader.commits.get(tip["commit"])
            tips.append({**tip, **(reader.snapshot(commit["tree"]) if commit else {"tree": None, "files": None, "paths_sha256": None})})
    finally:
        reader.batch.close()
    sizes, absent = object_sizes(repo, alternates, reader.types)
    archive_summary = object_summary(archive_objects, sizes)
    base_summary = object_summary(base_objects, sizes)
    if archive_summary["bytes"] > limits["max_archive_bytes"]:
        raise Stop("Archive uncompressed-byte limit exceeded")
    if base_summary["bytes"] > limits["max_base_bytes"]:
        raise Stop("Prerequisite snapshot uncompressed-byte limit exceeded")
    missing = [{"sha": oid, "type": reader.types[oid],
                "role": "prerequisite" if oid in base_objects else "archive"} for oid in absent]
    report = {"selection": selected, "ready": not issues and not missing,
              "graph_issues": issues, "missing_objects": missing,
              "inventory_complete": not any(x["type"] in ("commit", "tree") for x in missing),
              "history_commits": {"count": len(above), "sha256": hashlib.sha256(("\n".join(sorted(above)) + "\n").encode()).hexdigest()},
              "archive_objects": archive_summary, "prerequisite_objects": base_summary,
              "prerequisites": [{"commit": oid, **(bases[oid] or {"tree": None, "parents": None})} for oid in sorted(boundaries)],
              "tips": tips}
    return report, archive_objects, base_objects


def evidence(report):
    return {key: report[key] for key in ("history_commits", "archive_objects", "prerequisite_objects", "prerequisites", "tips")}


def initialize(path):
    run(["git", "init", "--bare", "--template=", "--initial-branch=restore", str(path)])
    if (Path(path) / "objects/info/alternates").exists():
        raise Stop("Isolated restoration unexpectedly has alternates")


def make_pack(repo, alternates, ids, path):
    with Path(path).open("xb") as stream:
        git(repo, "pack-objects", "--stdout", "--no-reuse-delta", "--threads=1",
            data=("\n".join(sorted(ids)) + "\n").encode(), stdout=stream,
            alternates=alternates, timeout=600)
    # With no --thin flag and no external alternate, index-pack must resolve
    # every delta using this pack alone. Check the exact indexed object set.
    with tempfile.TemporaryDirectory(prefix="pack-index-check-", dir=Path(path).parent) as check:
        initialize(check)
        git(check, "index-pack", str(path), timeout=600)
        with Path(path).with_suffix(".idx").open("rb") as stream:
            raw = git(check, "show-index", stdin=stream)
    indexed = {line.split()[1].decode() for line in raw.splitlines()}
    if indexed != ids:
        raise Stop("Non-thin pack object set differs from the complete inventory")


def prerequisite_seed(repo, alternates, selected, limits):
    reader = Inspector(repo, alternates, limits)
    try:
        commits = {oid: reader.commit(oid) for oid in selected["prerequisites"]}
        ids = set(commits) | reader.closure(c["tree"] for c in commits.values() if c)
    finally:
        reader.batch.close()
    sizes, missing = object_sizes(repo, alternates, reader.types)
    if missing:
        raise Stop(f"Prerequisite snapshot has {len(missing)} missing objects; no fetch performed")
    summary = object_summary(ids, sizes)
    if summary["bytes"] > limits["max_base_bytes"]:
        raise Stop("Prerequisite seed exceeds byte limit")
    return ids, summary


def verify(manifest_path, base, alternates, work_dir):
    manifest_path, work_dir = Path(manifest_path).resolve(), Path(work_dir).resolve()
    manifest = load_json(manifest_path)
    if manifest.get("format") != FORMAT:
        raise Stop("Unsupported archive manifest")
    selected = selection(manifest["selection"])
    limits = manifest.get("limits")
    if not isinstance(limits, dict) or set(limits) != set(DEFAULT_LIMITS) or any(not isinstance(v, int) or v < 1 for v in limits.values()):
        raise Stop("Invalid resource limits in manifest")
    bundle_info = manifest["bundle"]
    if bundle_info.get("file") != "research.bundle":
        raise Stop("Unexpected bundle filename")
    bundle = manifest_path.parent / "research.bundle"
    if bundle.stat().st_size != bundle_info["bytes"] or sha256_file(bundle) != bundle_info["sha256"]:
        raise Stop("Bundle size or SHA256 mismatch")
    checksum_file = manifest_path.with_name("manifest.sha256")
    if checksum_file.exists() and checksum_file.read_text().strip() != sha256_file(manifest_path) + "  manifest.json":
        raise Stop("Manifest SHA256 mismatch")
    if work_dir.exists():
        raise Stop("Restoration work directory must not already exist")
    seed_ids, seed_summary = prerequisite_seed(base, alternates, selected, limits)
    if seed_summary != manifest["evidence"]["prerequisite_objects"]:
        raise Stop("Prerequisite snapshot inventory mismatch")
    work_dir.mkdir(parents=True, exist_ok=False)
    restored = work_dir / "restore.git"
    initialize(restored)
    seed_pack = work_dir / "prerequisites.pack"
    make_pack(base, alternates, seed_ids, seed_pack)
    with seed_pack.open("rb") as stream:
        git(restored, "index-pack", "--stdin", stdin=stream, timeout=600)
    # Boundaries are an explicit contract, not a claim to archive their older
    # ancestry. They are the *only* shallow stops in this isolated repository.
    (restored / "shallow").write_text("\n".join(selected["prerequisites"]) + "\n")
    for oid in selected["prerequisites"]:
        git(restored, "update-ref", "refs/prerequisites/" + oid, oid)
    git(restored, "bundle", "verify", str(bundle), timeout=180)
    raw = git(restored, "bundle", "unbundle", str(bundle), timeout=600)
    observed = sorted(line.decode().split(" ", 1) for line in raw.splitlines())
    expected = sorted([tip["commit"], tip["ref"]] for tip in selected["tips"])
    if observed != expected:
        raise Stop("Bundle head list mismatch")
    for tip in selected["tips"]:
        git(restored, "update-ref", tip["ref"], tip["commit"])
    for path in (seed_pack, seed_pack.with_suffix(".idx")):
        path.unlink()
    if (restored / "objects/info/alternates").exists():
        raise Stop("Restored repository has forbidden alternate dependency")
    report, _, _ = inspect(restored, (), selected, limits)
    if not report["ready"] or evidence(report) != manifest["evidence"]:
        raise Stop("Restored history, trees, paths, modes, or object inventory mismatch")
    # Validates the content hashes of *all* seed and archive objects, including
    # deleted intermediate file versions, without executing or checking out files.
    git(restored, "fsck", "--full", "--strict", "--no-reflogs", "--no-dangling", timeout=600)
    result = {"verified": True, "manifest_sha256": sha256_file(manifest_path),
              "bundle_sha256": bundle_info["sha256"], "tips": len(selected["tips"]),
              "history_commits": report["history_commits"]["count"],
              "independent_object_store": True, "network_disabled": True,
              "only_shallow_boundaries": selected["prerequisites"]}
    (work_dir / "VERIFY_RESULT.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def archive(repo, alternates, selected, limits, output_dir):
    output_dir = Path(output_dir).resolve()
    if output_dir.exists():
        raise Stop("Archive output directory must not already exist")
    report, archive_ids, _ = inspect(repo, alternates, selected, limits)
    if not report["ready"]:
        raise Stop(f"Archive refused: {len(report['graph_issues'])} graph issues, {len(report['missing_objects'])} missing objects; run inventory")
    output_dir.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix="archive-build-", dir=output_dir.parent) as temporary:
        temporary = Path(temporary)
        pack = temporary / "history.pack"
        make_pack(repo, alternates, archive_ids, pack)
        bundle = output_dir / "research.bundle"
        with bundle.open("xb") as stream:
            stream.write(b"# v2 git bundle\n")
            for oid in selected["prerequisites"]:
                stream.write(f"-{oid} explicit snapshot prerequisite\n".encode())
            for tip in selected["tips"]:
                stream.write(f"{tip['commit']} {tip['ref']}\n".encode())
            stream.write(b"\n")
            with pack.open("rb") as source:
                shutil.copyfileobj(source, stream)
        manifest = {"format": FORMAT, "created_utc": datetime.now(timezone.utc).isoformat(),
                    "selection": selected, "limits": limits,
                    "scope": "All raw-parent history above explicit prerequisites; complete file snapshots and every intermediate version; prerequisites themselves require the stated snapshot objects.",
                    "bundle": {"file": "research.bundle", "bytes": bundle.stat().st_size, "sha256": sha256_file(bundle)},
                    "evidence": evidence(report), "tool_sha256": sha256_file(__file__)}
        manifest_path = output_dir / "manifest.json"
        manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
        (output_dir / "manifest.sha256").write_text(sha256_file(manifest_path) + "  manifest.json\n")
        result = verify(manifest_path, repo, alternates, temporary / "restore-test")
        (output_dir / "RESTORE_VERIFIED.json").write_text(json.dumps(result, indent=2) + "\n")
    (output_dir / "RESTORE.md").write_text(
        "# Restoring this research archive\n\n"
        "This bundle preserves every selected commit and file version above the explicit prerequisite commits in manifest.json. "
        "The prerequisites' older ancestry is outside the archive. Their exact commit/tree/blob snapshots are required. "
        "Obtain those snapshots independently in an existing local Git repository; this tool never fetches objects.\n\n"
        "Run with the accompanying archive_history.py and a new, empty destination path:\n\n"
        "```sh\npython3 archive_history.py verify --manifest /path/to/manifest.json "
        "--base /path/to/local-prerequisite-repo --work-dir /path/to/new-restore-directory\n```\n\n"
        "The resulting bare repository is new-restore-directory/restore.git. It has no alternates, remotes, or external object dependency. "
        "The named prerequisite commits are its only shallow boundaries. All selected branch names and exact tip SHA values are restored. "
        "Verification compares all preserved commit identities, full tip trees, path/mode/blob inventories and object inventories, then runs Git fsck. "
        "Files and historic workflows are never executed. RESTORE_VERIFIED.json certifies the creator's isolated local restore test; "
        "verify the uploaded asset's size and SHA256 separately before deleting any source ref.\n")
    return result


def parser():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="command", required=True)
    for name in ("inventory", "archive"):
        s = sub.add_parser(name)
        s.add_argument("--source", type=Path, required=True)
        s.add_argument("--selection", type=Path, required=True)
        s.add_argument("--alternate", type=Path, action="append", default=[])
        for key, default in DEFAULT_LIMITS.items():
            s.add_argument("--" + key.replace("_", "-"), type=int, default=default)
        s.add_argument("--report", type=Path) if name == "inventory" else s.add_argument("--output-dir", type=Path, required=True)
    s = sub.add_parser("verify")
    s.add_argument("--manifest", type=Path, required=True)
    s.add_argument("--base", type=Path, required=True)
    s.add_argument("--work-dir", type=Path, required=True)
    s.add_argument("--alternate", type=Path, action="append", default=[])
    return p


def main():
    args = parser().parse_args()
    try:
        alternates = object_directories(args.alternate)
        if args.command == "verify":
            result = verify(args.manifest, repository(args.base), alternates, args.work_dir)
        else:
            selected = selection(load_json(args.selection))
            limits = {key: getattr(args, key) for key in DEFAULT_LIMITS}
            if any(value < 1 for value in limits.values()):
                raise Stop("Resource limits must be positive")
            repo = repository(args.source)
            if args.command == "inventory":
                result, _, _ = inspect(repo, alternates, selected, limits)
                if args.report:
                    args.report.write_text(json.dumps(result, indent=2) + "\n")
            else:
                result = archive(repo, alternates, selected, limits, args.output_dir)
        print(json.dumps(result, indent=2))
        return 2 if args.command == "inventory" and not result["ready"] else 0
    except (Stop, OSError, ValueError, KeyError, TypeError) as exc:
        print(f"STOP: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
