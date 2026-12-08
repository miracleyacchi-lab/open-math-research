"""Regression checks for the publication failures seen in actual Actions logs."""

import importlib.util
import json
from pathlib import Path
import tempfile
import unittest


spec = importlib.util.spec_from_file_location("lean_preflight", Path(__file__).with_name("lean_preflight.py"))
preflight = importlib.util.module_from_spec(spec)
spec.loader.exec_module(preflight)


class LeanPreflightTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        (self.root / "lean-toolchain").write_text(preflight.TOOLCHAIN + "\n")
        (self.root / "lakefile.toml").write_text('name = "test"\n')
        (self.root / "lake-manifest.json").write_text(json.dumps({
            "packages": [{"name": name, "rev": revision} for name, revision in preflight.PINS.items()]
        }))
        (self.root / "ResearchVerification" / "Friedland").mkdir(parents=True)
        (self.root / "ResearchVerification" / "Smoke.lean").write_text("namespace ResearchVerification\nend ResearchVerification\n")
        self.entrypoint = self.root / "ResearchVerification.lean"
        self.entrypoint.write_text("import ResearchVerification.Smoke\n")

    def test_new_module_cannot_silently_escape_verification(self):
        # Same failure as runs 47965543193 and 47944531547.
        module = self.root / "ResearchVerification" / "Friedland" / "NewResult.lean"
        module.write_text("namespace ResearchVerification\nend ResearchVerification\n")
        original = self.entrypoint.read_bytes()
        with self.assertRaisesRegex(preflight.PreflightError, "Missing active root imports"):
            preflight.check_project(self.root)
        self.assertEqual(self.entrypoint.read_bytes(), original)
        report = preflight.check_project(self.root, sync_imports=True)
        self.assertEqual(report["added_imports"], ["ResearchVerification.Friedland.NewResult"])
        self.assertEqual(report["active_module_count"], 2)
        self.assertEqual(preflight.check_project(self.root, sync_imports=True)["added_imports"], [])

    def test_dependency_drift_fails_before_sync(self):
        (self.root / "lean-toolchain").write_text("leanprover/lean4:nightly\n")
        with self.assertRaisesRegex(preflight.PreflightError, "lean-toolchain"):
            preflight.check_project(self.root, sync_imports=True)

    def test_pinned_dependency_mismatch_is_rejected(self):
        manifest = self.root / "lake-manifest.json"
        data = json.loads(manifest.read_text())
        data["packages"][0]["rev"] = "different"
        manifest.write_text(json.dumps(data))
        with self.assertRaisesRegex(preflight.PreflightError, "expected revision"):
            preflight.check_project(self.root)

    def test_duplicate_or_deleted_modules_require_explicit_repair(self):
        self.entrypoint.write_text("import ResearchVerification.Smoke\n" * 2)
        with self.assertRaisesRegex(preflight.PreflightError, "Duplicate"):
            preflight.check_project(self.root, sync_imports=True)
        self.entrypoint.write_text("import ResearchVerification.Deleted\n")
        with self.assertRaisesRegex(preflight.PreflightError, "missing source files"):
            preflight.check_project(self.root, sync_imports=True)

    def test_fingerprint_changes_when_proof_source_changes(self):
        before = preflight.check_project(self.root)["verification_input_sha256"]
        (self.root / "ResearchVerification" / "Smoke.lean").write_text("-- changed proof input\n")
        after = preflight.check_project(self.root)["verification_input_sha256"]
        self.assertNotEqual(before, after)

    def test_commented_import_does_not_count(self):
        self.entrypoint.write_text("-- import ResearchVerification.Smoke\n")
        with self.assertRaisesRegex(preflight.PreflightError, "Missing active root imports"):
            preflight.check_project(self.root)


if __name__ == "__main__":
    unittest.main()
