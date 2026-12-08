"""Verify exact artifacts and review/source locks, not mathematical truth."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
def sha(data): return hashlib.sha256(data).hexdigest()
def blob(data): return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def read(name): return json.loads((ROOT/name).read_text())
def main():
    manifest=read("MANIFEST.json")
    expected={r["path"] for r in manifest["files"]}|{"MANIFEST.json"}
    actual={p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*")
            if p.is_file() and "__pycache__" not in p.parts}
    assert actual==expected,(actual-expected,expected-actual)
    for r in manifest["files"]:
        b=(ROOT/r["path"]).read_bytes()
        assert len(b)==r["bytes"] and sha(b)==r["sha256"] and blob(b)==r["git_blob"],r["path"]
    sources=read("SOURCE_MANIFEST.json")
    for r in sources:
        b=(ROOT/r["local"]).read_bytes()
        assert sha(b)==r["sha256"] and blob(b)==r["git_blob"],r["local"]
        assert r["repository"] and r["source_commit"] and r["repository_path"]
    proof=(ROOT/"PROOF.md").read_text()
    components=read("PROOF_COMPONENTS.json")
    for r in components:
        start="<!-- BEGIN COMPONENT: "+r["path"]+" -->\n"
        end="<!-- END COMPONENT: "+r["path"]+" -->\n"
        content=proof.split(start)[1].split(end)[0].encode()
        assert content==(ROOT/r["path"]).read_bytes() and sha(content)==r["sha256"],r["path"]
    locks=read("REVIEW_LOCKS.json")
    for r in locks:
        assert sha((ROOT/r["target"]).read_bytes())==r["sha256"],r["target"]
        for review in r["reviews"]: assert r["sha256"] in (ROOT/review).read_text(),review
    geometry=read("geometry/SQRT_SURPLUS_CHECKS.json")
    assert geometry["status"]=="PASS"
    assert geometry["proof_sha256"]==sha((ROOT/"geometry/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md").read_bytes())
    arithmetic=read("root/SQRT_TAIL_CHECKS.json")
    assert arithmetic["status"]=="PASS"
    for name,expected_sha in arithmetic["proofs"].items():
        location="geometry" if name.startswith("SQRT_SURPLUS") else "root"
        assert sha((ROOT/location/name).read_bytes())==expected_sha
    mixed=read("mixed/UNIVERSAL_PAIR_CHECKS.json")
    assert mixed["proof_sha256"]==sha((ROOT/"mixed/UNIVERSAL_PAIR_TRANSFER.md").read_bytes())
    assert mixed["verifier_sha256"]==sha((ROOT/"mixed/verify_universal_pair.py").read_bytes())
    for row in read("mixed/REVISION_AUDIT.json")["artifacts"]:
        assert sha((ROOT/"mixed"/row["local"]).read_bytes())==row["sha256"],row["local"]
    subprocess.run([sys.executable,str(ROOT/"baseline/verify_bundle.py")],check=True)
    print(json.dumps(dict(status="PASS",manifest_files=len(manifest["files"]),
          exact_source_files=len(sources),verbatim_components=len(components),
          current_review_targets=len(locks),baseline_preserved=True)))
if __name__=="__main__": main()

