#!/usr/bin/env python3
"""Verify saved bytes and evidence bindings, not the geometric theorem."""
from pathlib import Path
import ast
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def check_entries(base, entries):
    for row in entries:
        path = base / row["path"]
        assert path.is_file(), path
        assert digest(path) == row["sha256"], path
        if "bytes" in row:
            assert path.stat().st_size == row["bytes"], path

manifest = json.loads((HERE / "ARTIFACT_MANIFEST.json").read_text())
check_entries(HERE, manifest["artifacts"])
check_entries(ROOT, manifest["repository_inputs"])
sources = json.loads((HERE / "nu3/SOURCE_MANIFEST.json").read_text())
check_entries(ROOT, sources["files"])
nu3 = json.loads((HERE / "nu3/ARTIFACT_MANIFEST.json").read_text())
check_entries(HERE / "nu3", nu3["files"])

proof_hash = digest(HERE / "nu3/FULL_PAIRED_NU3_CAP.md")
tail_hash = digest(HERE / "EXACT_BOTH_PARITY_TAIL.md")
audit = (HERE / "INDEPENDENT_MATHEMATICAL_AUDIT.md").read_text()
assert proof_hash in audit and tail_hash in audit
assert nu3["proof_sha256"] == proof_hash
tail_controls = json.loads((HERE / "BOTH_PARITY_ARITHMETIC_CHECKS.json").read_text())
assert tail_controls["status"] == "PASS" and tail_controls["tail_sha256"] == tail_hash
for name in ("nu3/FULL_CAP_CHECKS.json", "nu3/LITERAL_STRIPE_CHECKS.json"):
    report = json.loads((HERE / name).read_text())
    assert report["status"] == "PASS"
    assert report["proof_sha256"] == proof_hash

literal = json.loads((HERE / "nu3/LITERAL_STRIPE_CHECKS.json").read_text())
assert digest(ROOT / literal["utility_source"]) == literal["utility_sha256"]
for case in literal["literal_cases"]:
    factor_path = HERE / "nu3" / f"LITERAL_FACTORS_A{case['a']}_G{case['gamma']}.json"
    data = json.loads(factor_path.read_text())
    canonical = json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
    assert hashlib.sha256(canonical).hexdigest() == case["factor_data_sha256"]
    assert case["homogeneous_rank"] == 3 * case["a"]
    assert case["augmented_rank"] == 3 * case["a"] + case["gamma"]
    assert case["nonzero_actual_core_tail_corrections"] > 0

lean = json.loads((HERE / "LEAN_LOCAL_CHECKS.json").read_text())
assert lean["status"] == "PASS"
assert lean["source_sha256"] == digest(ROOT / "ResearchVerification/Friedland/SparseRootNorm.lean")
assert all(command["exit_code"] == 0 for command in lean["commands"])
assert len(lean["theorem_axioms"]) == 5
assert all(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
           for axioms in lean["theorem_axioms"].values())

links = 0
for path in HERE.rglob("*.md"):
    for target in re.findall(r"\]\(([^)]+)\)", path.read_text()):
        if "://" in target or target.startswith("#"):
            continue
        relative = target.split("#", 1)[0]
        base = ROOT / "Friedland" if path.name == "LEDGER_ENTRY.md" else path.parent
        assert (base / relative).exists(), (path, target)
        links += 1
for path in HERE.rglob("*.py"):
    ast.parse(path.read_text(), filename=str(path))
for path in HERE.rglob("*.json"):
    json.loads(path.read_text())

print(json.dumps({
    "status": "PASS", "artifact_files": len(manifest["artifacts"]),
    "repository_inputs": len(manifest["repository_inputs"]),
    "inherited_nu3_sources": len(sources["files"]),
    "relative_document_links": links, "literal_factor_recipes": 4,
    "formal_theorems": 5,
    "scope": "Saved-file integrity and evidence bindings only; no geometric proof or full-project Lean execution is inferred from hashes.",
}, indent=2))
