import subprocess
import tempfile
from pathlib import Path
import unittest
from friedland_submission_inventory import Inventory, imports


class SubmissionInventoryTests(unittest.TestCase):
    def test_header(self):
        self.assertEqual(imports("/- outer /- nested -/ -/\nimport Mathlib\n-- hi\nimport ResearchVerification.A\nnamespace Foo\n"), ["Mathlib", "ResearchVerification.A"])
        with self.assertRaises(ValueError):
            imports("import\n")

    def test_pinned_closure(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            subprocess.run(["git","init","-q",str(root)], check=True)
            def git(*args):
                return subprocess.check_output(["git","-C",str(root),*args])
            p = root/"ResearchVerification"
            p.mkdir()
            (p/"A.lean").write_text("import Mathlib\n#check Nat\n")
            (p/"B.lean").write_text("import ResearchVerification.A\n")
            (p/"C.lean").write_text("import ResearchVerification.A\n")
            (p/"D.lean").write_text("import ResearchVerification.B\nimport ResearchVerification.C\n")
            git("add",".")
            git("-c","user.name=test","-c","user.email=test@example.invalid","commit","-qm","fixture")
            sha = git("rev-parse","HEAD").decode().strip()
            (p/"A.lean").write_text("import ResearchVerification.Missing\n")
            inv = Inventory(root, sha)
            try:
                result = inv.report(["ResearchVerification.D"])
                self.assertEqual(result["reachable_modules"],4)
                self.assertEqual(result["shared_direct_dependency_modules"],1)
                self.assertEqual(result["external_imports"],["Mathlib"])
                self.assertEqual(result["review_flag_counts"]["diagnostic_command"],1)
                self.assertEqual(result["dependency_first"][0]["module"],"ResearchVerification.A")
            finally:
                inv.close()


if __name__ == "__main__":
    unittest.main()
