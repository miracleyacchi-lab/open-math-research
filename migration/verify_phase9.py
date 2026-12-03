#!/usr/bin/env python3
"""Recheck the exact archived phase9 sources in an isolated temporary directory."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "Erdos1052/Lean/legacy/phase9-378456c"
PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EVIDENCE = {
    "verify.py": "281d5754f8f048e0eb01992e7f3c1b169a26656a49ef34628a2893fe2c385fae",
    "verification.json": "56928f1863081bb19b2bec2562e89dcbd81de68f6afd7cb4b31fc3c87b760670",
    "PRIOR_PHASE8_verification.json": "29e29cc5a894012adfc9c6d28b599accc05c5f5bba6e2be6f1cad997aec01e90",
    "PROVENANCE.json": "f9d67b43de2c944664c44a48aa37805ad1c66a84e6428e64de8ba92b676f0bd2",
    "MANIFEST.json": "ad61073d3020b1c06644227fbd07e7550e16dd26868157a6a1a3358e74cc0a57",
}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def inventory():
    assert (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
    packages = {p["name"]: p for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]}
    assert packages["mathlib"]["rev"] == PIN
    assert packages["formal_conjectures"]["rev"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    for name, sha in EVIDENCE.items():
        assert digest(SOURCE / name) == sha, ("evidence mismatch", name)
    old = json.loads((SOURCE / "verification.json").read_text())
    assert old["mathlib_commit"] == PIN and "4.33.1" in old["lean_version"]
    hashes = {p.name: digest(p) for p in SOURCE.glob("*.lean")}
    assert len(hashes) == 66 and hashes == old["lean_source_sha256"]
    assert len(old["lean_checks"]) == 66
    assert all(c["exit_code"] == 0 for c in old["lean_checks"])
    assert len({r["theorem"] for r in old["axiom_reports"]}) == 293
    assert all(set(r["axioms"]) <= ALLOWED for r in old["axiom_reports"])
    print("SOURCE_INVENTORY_OK: 66 files; 293 historical audited declarations", flush=True)
    return old

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    old = inventory()
    if args.check_only:
        return
    mathlib = ROOT / ".lake/packages/mathlib"
    with tempfile.TemporaryDirectory(prefix="legacy-lean-") as directory:
        work = Path(directory)
        for name in list(old["lean_source_sha256"]) + list(EVIDENCE):
            shutil.copyfile(SOURCE / name, work / name)
        spec = importlib.util.spec_from_file_location("archived_verifier", work / "verify.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        original_run = module.run

        def run(cmd, cwd, env):
            # Lake dependencies are installed by the root project's pinned manifest.
            # The original verifier used a standalone Mathlib checkout.
            if cmd == ["lake", "env", "printenv", "LEAN_PATH"]:
                return original_run(cmd, ROOT, env)
            return original_run(cmd, cwd, env)

        module.run = run
        sys.argv = [str(work / "verify.py"), "--mathlib", str(mathlib)]
        module.main()
        fresh = json.loads((work / "verification.json").read_text())
        assert fresh["lean_source_sha256"] == old["lean_source_sha256"]
        assert fresh["reused_preexisting_local_oleans"] is False
        assert {c["file"] for c in fresh["lean_checks"]} == set(old["lean_source_sha256"])
        assert len(fresh["lean_checks"]) == 66
        assert all(c["exit_code"] == 0 for c in fresh["lean_checks"])
        old_reports = {(r["theorem"], tuple(sorted(r["axioms"]))) for r in old["axiom_reports"]}
        fresh_reports = {(r["theorem"], tuple(sorted(r["axioms"]))) for r in fresh["axiom_reports"]}
        assert old_reports == fresh_reports, ("axiom report mismatch", old_reports - fresh_reports, fresh_reports - old_reports)
        assert all(set(r["axioms"]) <= ALLOWED for r in fresh["axiom_reports"])
        assert fresh["unique_audited_declarations"] == 293
        assert fresh["absolute_H2_bound_proved"] is False
        print("PHASE9_66_FILES_293_HISTORICAL_DECLARATIONS_REPRODUCED", flush=True)

if __name__ == "__main__":
    main()
