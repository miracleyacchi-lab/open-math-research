"""Verify saved proofs, exact-source identities, and recorded control scopes."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def check_files(base, records):
    for item in records:
        data = (base / item["path"]).read_bytes()
        assert len(data) == item["bytes"], item["path"]
        assert sha(data) == item["sha256"], item["path"]
    return len(records)


def main():
    manifest = json.loads((HERE / "MANIFEST.json").read_text())
    count = check_files(HERE, manifest["files"])
    expected = {item["path"] for item in manifest["files"]}
    actual = {str(p.relative_to(HERE)) for p in HERE.rglob("*")
              if p.is_file() and "__pycache__" not in p.parts
              and p != HERE / "MANIFEST.json"}
    assert actual == expected, {"missing": sorted(expected-actual), "extra": sorted(actual-expected)}

    frozen = {
        "normal/PROOF.md": "84bf156d72afd622eafe57040324d81e8e5ac1eb078d2ff80b09233ae9c3dbd8",
        "normal/SHARP_FIXED_NORMAL_IMAGE.md": "7b0eee2a46fd26bbbbeff7180930580fda3d9695f81a13430dc4a4d203448466",
        "normal/BRIDGE_TO_ORIGINAL.md": "aa448135a043d952094085df012586149f4725b75701c7cce04eb83266b7a133",
        "forest/FOREST_CLUSTER_CAPACITY.md": "9c0ec8eb9bb2cde95c0c24098e76d8632302b0d0d548d30bdd004cc9e65982f6",
        "forest/CONCENTRATED_DEMAND_SCOPE.md": "0f997e078094e37a27d972363ca700485551a698a49221ed33dab4ae5a16ad84",
        "controls/actual_normal/verify_full_band.py": "2988280ef1ddf4e4070955e90191d624e2c1a5f42ec6e0bb6180b644c3d981db",
    }
    for path, digest in frozen.items():
        assert sha((HERE / path).read_bytes()) == digest, path

    forest_manifest = json.loads((HERE / "forest/MANIFEST.json").read_text())
    check_files(HERE / "forest", forest_manifest)
    raw_manifest = json.loads((HERE / "controls/actual_normal/MANIFEST.json").read_text())
    raw_records = raw_manifest if isinstance(raw_manifest, list) else raw_manifest["files"]
    check_files(HERE / "controls/actual_normal", raw_records)

    dependency_records = json.loads((HERE / "SOURCE_DEPENDENCIES.json").read_text())
    history = json.loads((HERE / "history/literature_source_snapshot.json").read_text())
    source_count = 0
    for records, commit in [(dependency_records, None),
                            (history["files"], history["reviewed_commit"])]:
        for record in records:
            revision = record.get("commit", commit)
            data = subprocess.check_output(
                ["git", "show", revision + ":" + record["path"]], cwd=REPO)
            assert len(data) == record["bytes"], record["path"]
            assert sha(data) == record["sha256"], record["path"]
            assert blob(data) == record["git_blob"], record["path"]
            source_count += 1

    capacity = json.loads((HERE / "forest/CAPACITY_CHECKS.json").read_text())
    assert capacity["status"] == "PASS"
    assert capacity["all_integer_partitions_checked"] == 28628
    assert capacity["prescribed_supply_minimum_checks"] == 465
    assert capacity["budget_maximum_checks"] == 4585
    assert capacity["unrestricted_inverse_checks"] == 4582

    raw = json.loads((HERE / "controls/actual_normal/results/overall_verification.json").read_text())
    assert raw["status"] == "COMPLETE_WITH_RECORDED_RANK_DROP"
    assert raw["total_systems"] == 41 and raw["total_entry_comparisons"] == 118307
    assert raw["all_raw_matrices_equal_predicted_entrywise"]
    assert raw["initial_rank_drop_systems"] == 2
    assert raw["explicit_coordinate_repair_systems"] == 2
    assert len(raw["coverage"]) == 18
    assert all(row["same_rational_configuration_passes_both_primes"] for row in raw["coverage"])
    replay = json.loads((HERE / "controls/ROOT_REPLAY.json").read_text())
    assert replay["status"] == "PASS" and replay["result_json_files_compared"] == 43

    checked_links = 0
    for target in re.findall(r"\[[^\]]+\]\(([^)]+)\)", (HERE / "README.md").read_text()):
        if "://" in target or target.startswith("#"):
            continue
        assert (HERE / target.split("#", 1)[0]).exists(), target
        checked_links += 1
    ledger = (REPO / "Friedland/LEDGER.md").read_text()
    entry = (HERE / "LEDGER_ENTRY.md").read_text()
    assert entry in ledger
    print(json.dumps({
        "status": "PASS", "package_files": count,
        "frozen_proof_and_raw_code_files": len(frozen),
        "direct_and_changed_source_records": source_count,
        "source_identity_errors": 0, "readme_local_links": checked_links,
        "ledger_entry_present": True,
        "normal_raw_systems": 41, "raw_entry_comparisons": 118307,
        "recorded_nongeneric_rank_drops": 2, "explicit_repairs": 2,
        "scope": "Saved-file identity and control-result verification; universal mathematics is in the reviewed proofs, original square parent remains open."
    }, indent=2))


if __name__ == "__main__":
    main()
