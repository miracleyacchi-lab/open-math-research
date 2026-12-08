#!/usr/bin/env python3
"""Offline recovery tests using synthetic, disposable Git repositories only."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


TOOL = Path(__file__).with_name("archive_history.py")
ENV = dict(os.environ)
for _key in list(ENV):
    if _key.startswith("GIT_"):
        ENV.pop(_key)
ENV.update(
    GIT_ALLOW_PROTOCOL="",
    GIT_NO_LAZY_FETCH="1",
    GIT_NO_REPLACE_OBJECTS="1",
    GIT_CONFIG_NOSYSTEM="1",
    GIT_CONFIG_GLOBAL=os.devnull,
    GIT_TERMINAL_PROMPT="0",
    GIT_AUTHOR_NAME="Archive fixture",
    GIT_AUTHOR_EMAIL="fixture@example.invalid",
    GIT_COMMITTER_NAME="Archive fixture",
    GIT_COMMITTER_EMAIL="fixture@example.invalid",
    GIT_AUTHOR_DATE="1700000000 +0000",
    GIT_COMMITTER_DATE="1700000000 +0000",
)


def command(argv, data=None, check=True):
    result = subprocess.run(
        list(map(str, argv)), input=data, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, env=ENV, timeout=90,
    )
    if check and result.returncode:
        raise AssertionError(
            f"{argv!r} exited {result.returncode}\n"
            + result.stdout.decode("utf-8", "replace")[-1500:]
            + result.stderr.decode("utf-8", "replace")[-3000:]
        )
    return result


def git(repo, *args, data=None, check=True):
    return command(["git", "--git-dir=" + str(repo), *args], data, check)


def init(repo):
    command(["git", "init", "--bare", "--template=", repo])
    return repo


class ArchiveHistoryTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="history-bundle-fixture-", dir="/tmp")
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.source = init(self.root / "source.git")
        self.base_tree, self.base_blobs, self.base_tree_objects = self.tree(
            {"base.txt": ("100644", b"unchanged baseline\r\n")}
        )
        self.base = self.commit(self.base_tree, message="baseline")
        self.base_objects = self.base_tree_objects | {self.base}
        git(self.source, "update-ref", "refs/heads/base", self.base)

    def tree(self, files):
        """Make exact binary/symlink/executable blobs, including nested trees."""
        blobs = {}
        objects = set()
        hierarchy = {}
        for path, (mode, data) in sorted(files.items()):
            sha = git(self.source, "hash-object", "-w", "--stdin", data=data).stdout.decode().strip()
            blobs[path] = sha
            objects.add(sha)
            cursor = hierarchy
            components = path.split("/")
            for part in components[:-1]:
                cursor = cursor.setdefault(part, {})
            cursor[components[-1]] = (mode, sha)

        def write_tree(entries):
            rows = []
            for name, value in sorted(entries.items()):
                if isinstance(value, dict):
                    mode, kind, sha = "040000", "tree", write_tree(value)
                else:
                    mode, sha = value
                    kind = "blob"
                rows.append(f"{mode} {kind} {sha}\t".encode() + name.encode("utf-8") + b"\0")
            sha = git(self.source, "mktree", "-z", data=b"".join(rows)).stdout.decode().strip()
            objects.add(sha)
            return sha

        return write_tree(hierarchy), blobs, objects

    def commit(self, tree, parents=(), message="fixture"):
        args = ["commit-tree", tree]
        for parent in parents:
            args.extend(["-p", parent])
        return git(self.source, *args, data=(message + "\n").encode()).stdout.decode().strip()

    def selection(self, tips, prerequisites=None, name="selection.json"):
        selection = {
            "schema": 1,
            "tips": [{"ref": ref, "commit": commit} for ref, commit in tips],
            "prerequisites": [self.base] if prerequisites is None else prerequisites,
        }
        path = self.root / name
        path.write_text(json.dumps(selection), encoding="utf-8")
        return path

    def invoke(self, *args, check=True):
        return command([sys.executable, TOOL, *args], check=check)

    def archive(self, selection, source=None, alternate=None):
        output = self.root / "archive"
        args = ["archive", "--source", source or self.source,
                "--selection", selection, "--output-dir", output]
        if alternate:
            args.extend(["--alternate", alternate])
        self.invoke(*args)
        self.assertTrue((output / "research.bundle").is_file())
        self.assertTrue((output / "manifest.json").is_file())
        self.assertTrue((output / "RESTORE_VERIFIED.json").is_file())
        return output

    def seed_only_base(self):
        """Copy only the boundary snapshot, never any research-history object."""
        seed = init(self.root / "base-only.git")
        for sha in self.base_objects:
            source = self.source / "objects" / sha[:2] / sha[2:]
            target = seed / "objects" / sha[:2] / sha[2:]
            target.parent.mkdir(exist_ok=True)
            shutil.copyfile(source, target)
        (seed / "shallow").write_text(self.base + "\n")
        git(seed, "update-ref", "refs/heads/base", self.base)
        self.assertFalse((seed / "objects/info/alternates").exists())
        return seed

    def verify(self, output, seed, check=True):
        work = self.root / "independent-restore"
        result = self.invoke(
            "verify", "--manifest", output / "manifest.json",
            "--base", seed, "--work-dir", work, check=check,
        )
        return work / "restore.git", result

    def inventory(self, selection):
        report = self.root / "inventory.json"
        result = self.invoke(
            "inventory", "--source", self.source, "--selection", selection,
            "--report", report, check=False,
        )
        self.assertTrue(report.is_file(), result.stderr.decode("utf-8", "replace"))
        return json.loads(report.read_text()), result

    def test_roundtrip_preserves_deleted_versions_binary_bytes_and_modes(self):
        original = b"research draft that is absent at the selected tip\x00\xff\r\n"
        middle_tree, middle_blobs, _ = self.tree({
            "base.txt": ("100644", b"unchanged baseline\r\n"),
            "discarded.txt": ("100644", original),
        })
        middle = self.commit(middle_tree, [self.base], "intermediate version")
        binary = bytes(range(256)) + b"\x00\r\n\xff"
        final_tree, final_blobs, _ = self.tree({
            "base.txt": ("100644", b"unchanged baseline\r\n"),
            "bin/run.sh": ("100755", b"#!/bin/sh\nprintf 'fixture\\n'\n"),
            "data/binary.dat": ("100644", binary),
            "latest": ("120000", b"data/binary.dat"),
            "資料.txt": ("100644", "exact Unicode path\n".encode()),
        })
        tip = self.commit(final_tree, [middle], "remove earlier draft")
        selection = self.selection([("refs/heads/research/a", tip)])
        expected_tree = git(self.source, "ls-tree", "-rz", tip).stdout
        output = self.archive(selection)
        seed = self.seed_only_base()
        self.source.rename(self.root / "source-no-longer-at-original-path.git")
        restored, _ = self.verify(output, seed)
        self.assertFalse((restored / "objects/info/alternates").exists())
        self.assertEqual(git(restored, "rev-parse", "refs/heads/research/a").stdout.decode().strip(), tip)
        self.assertEqual(git(restored, "ls-tree", "-rz", tip).stdout, expected_tree)
        self.assertEqual(git(restored, "cat-file", "blob", middle_blobs["discarded.txt"]).stdout, original)
        self.assertEqual(git(restored, "cat-file", "blob", final_blobs["data/binary.dat"]).stdout, binary)
        self.assertEqual(git(restored, "rev-parse", middle + "^{tree}").stdout.decode().strip(), middle_tree)
        self.assertIn(b"100755 blob", expected_tree)
        self.assertIn(b"120000 blob", expected_tree)
        git(restored, "fsck", "--full", "--strict", "--no-reflogs")

    def test_merge_preserves_both_parent_histories(self):
        left_tree, left_blobs, _ = self.tree({"left.txt": ("100644", b"left arm\n")})
        left = self.commit(left_tree, [self.base], "left")
        right_tree, right_blobs, _ = self.tree({"right-only.txt": ("100644", b"right arm old version\n")})
        right = self.commit(right_tree, [self.base], "right")
        merged_tree, _, _ = self.tree({"merged.txt": ("100644", b"both older files removed\n")})
        merged = self.commit(merged_tree, [left, right], "merge")
        selection = self.selection([("refs/heads/research/merged", merged)])
        output = self.archive(selection)
        restored, _ = self.verify(output, self.seed_only_base())
        self.assertEqual(git(restored, "rev-parse", merged + "^1").stdout.decode().strip(), left)
        self.assertEqual(git(restored, "rev-parse", merged + "^2").stdout.decode().strip(), right)
        self.assertEqual(git(restored, "cat-file", "blob", left_blobs["left.txt"]).stdout, b"left arm\n")
        self.assertEqual(git(restored, "cat-file", "blob", right_blobs["right-only.txt"]).stdout, b"right arm old version\n")

    def test_missing_blob_is_reported_and_archive_is_refused(self):
        tree, blobs, _ = self.tree({"missing.bin": ("100644", b"unavailable unique payload")})
        tip = self.commit(tree, [self.base], "missing blob")
        missing = blobs["missing.bin"]
        (self.source / "objects" / missing[:2] / missing[2:]).unlink()
        # A partial-clone declaration must not make inspection fetch implicitly.
        git(self.source, "config", "remote.origin.promisor", "true")
        git(self.source, "config", "remote.origin.partialclonefilter", "blob:none")
        git(self.source, "config", "remote.origin.url", "file:///nonexistent-offline-fixture.git")
        selection = self.selection([("refs/heads/research/missing", tip)])
        report, result = self.inventory(selection)
        self.assertEqual(result.returncode, 2)
        self.assertFalse(report["ready"])
        self.assertIn(missing, json.dumps(report["missing_objects"]))
        output = self.root / "rejected-archive"
        result = self.invoke("archive", "--source", self.source, "--selection", selection,
                             "--output-dir", output, check=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse((output / "RESTORE_VERIFIED.json").exists())

    def test_declared_shallow_stop_cannot_hide_missing_intermediate_parent(self):
        first = self.commit(self.base_tree, [self.base], "missing intermediate")
        shallow_middle = self.commit(self.base_tree, [first], "declared shallow middle")
        tip = self.commit(self.base_tree, [shallow_middle], "tip beyond the gap")
        (self.source / "objects" / first[:2] / first[2:]).unlink()
        (self.source / "shallow").write_text(shallow_middle + "\n")
        selection = self.selection([("refs/heads/research/gap", tip)])
        report, result = self.inventory(selection)
        self.assertEqual(result.returncode, 2)
        self.assertFalse(report["ready"])
        self.assertIn(first, json.dumps(report))
        self.assertTrue(report["graph_issues"])
        output = self.root / "rejected-gap-archive"
        result = self.invoke("archive", "--source", self.source, "--selection", selection,
                             "--output-dir", output, check=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse((output / "RESTORE_VERIFIED.json").exists())

    def test_missing_history_below_explicit_prerequisite_is_allowed(self):
        missing_ancestor = "1" * 40
        raw = (f"tree {self.base_tree}\nparent {missing_ancestor}\n"
               "author Archive fixture <fixture@example.invalid> 1700000000 +0000\n"
               "committer Archive fixture <fixture@example.invalid> 1700000000 +0000\n"
               "\nexplicit boundary with deliberately unavailable older history\n").encode()
        self.base = git(self.source, "hash-object", "-t", "commit", "-w", "--stdin", data=raw).stdout.decode().strip()
        self.base_objects = self.base_tree_objects | {self.base}
        (self.source / "shallow").write_text(self.base + "\n")
        tip = self.commit(self.base_tree, [self.base], "selected history above explicit boundary")
        selection = self.selection([("refs/heads/research/shallow-ok", tip)])
        report, result = self.inventory(selection)
        self.assertEqual(result.returncode, 0)
        self.assertTrue(report["ready"])
        output = self.archive(selection)
        restored, _ = self.verify(output, self.seed_only_base())
        self.assertEqual(git(restored, "cat-file", "commit", self.base).stdout, raw)
        self.assertNotEqual(git(restored, "cat-file", "-e", missing_ancestor, check=False).returncode, 0)
        self.assertIn(self.base, (restored / "shallow").read_text().splitlines())

    def test_alternate_only_source_produces_independent_bundle(self):
        tree, blobs, _ = self.tree({"alternate.txt": ("100644", b"bytes supplied solely by an alternate\n")})
        tip = self.commit(tree, [self.base], "alternate-only source")
        selection = self.selection([("refs/heads/research/alternate", tip)])
        empty_source = init(self.root / "empty-source.git")
        output = self.archive(selection, source=empty_source, alternate=self.source)
        self.assertFalse((empty_source / "objects/info/alternates").exists())
        seed = self.seed_only_base()
        self.source.rename(self.root / "unavailable-former-alternate.git")
        restored, _ = self.verify(output, seed)
        self.assertFalse((restored / "objects/info/alternates").exists())
        self.assertEqual(git(restored, "cat-file", "blob", blobs["alternate.txt"]).stdout,
                         b"bytes supplied solely by an alternate\n")

    def test_pack_can_be_indexed_without_any_prerequisite_delta_base(self):
        baseline = bytes(range(256)) * 64
        self.base_tree, self.base_blobs, self.base_tree_objects = self.tree({
            "data.bin": ("100644", baseline),
        })
        self.base = self.commit(self.base_tree, message="large similar baseline")
        self.base_objects = self.base_tree_objects | {self.base}
        tree, _, _ = self.tree({"data.bin": ("100644", baseline[:-32] + b"different final bytes\n")})
        tip = self.commit(tree, [self.base], "similar blob that could tempt a thin delta")
        selection = self.selection([("refs/heads/research/nonthin", tip)])
        output = self.archive(selection)
        header, separator, pack = (output / "research.bundle").read_bytes().partition(b"\n\n")
        self.assertTrue(header.startswith(b"# v2 git bundle\n"))
        self.assertEqual(separator, b"\n\n")
        self.assertTrue(pack.startswith(b"PACK"))
        isolated = init(self.root / "pack-only.git")
        self.assertFalse((isolated / "objects/info/alternates").exists())
        # No --fix-thin, no seeded objects: external delta bases cannot resolve.
        git(isolated, "index-pack", "--stdin", data=pack)
        self.assertNotEqual(git(isolated, "cat-file", "-e", self.base, check=False).returncode, 0)
        self.assertNotEqual(git(isolated, "cat-file", "-e", self.base_blobs["data.bin"], check=False).returncode, 0)
        self.assertEqual(git(isolated, "cat-file", "-t", tip).stdout, b"commit\n")

    def test_changed_bundle_bytes_are_rejected(self):
        tip = self.commit(self.base_tree, [self.base], "tamper target")
        selection = self.selection([("refs/heads/research/tamper", tip)])
        output = self.archive(selection)
        bundle = output / "research.bundle"
        data = bytearray(bundle.read_bytes())
        data[-1] ^= 1
        bundle.write_bytes(data)
        _, result = self.verify(output, self.seed_only_base(), check=False)
        self.assertNotEqual(result.returncode, 0)

    def test_manifest_ref_must_match_bundle_header(self):
        tip = self.commit(self.base_tree, [self.base], "identity target")
        selection = self.selection([("refs/heads/research/original", tip)])
        output = self.archive(selection)
        manifest_path = output / "manifest.json"
        manifest = json.loads(manifest_path.read_text())
        manifest["selection"]["tips"][0]["ref"] = "refs/heads/research/substituted"
        manifest_path.write_text(json.dumps(manifest))
        _, result = self.verify(output, self.seed_only_base(), check=False)
        self.assertNotEqual(result.returncode, 0)


if __name__ == "__main__":
    unittest.main()
