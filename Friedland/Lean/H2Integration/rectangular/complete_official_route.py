#!/usr/bin/env python3
"""Reproduce all 26 pinned rectangular H2 submission drafts and check their DAG.

Only the three required composite Lean sources are materialized; the square
certificate generation is deliberately excluded. Import two successful receipts
from fixed GitHub Actions artifacts only after verifying inputs and raw logs.
No upstream submission or mathematical closure is inferred from static lint.
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from assemble_parent import BASE, HERE, sha, blob, TARGET
from route import route
from full_route import prepare, key

FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
ORIGINAL = "4a1e3de93ad59298bf613d82bd2a2cd660dd66c1"
MANIFEST_BLOB = "4a370d104ed7be5acc199dc300e1f9c2bb4a265a"
ROOT_FILE = "reductions/" + TARGET + ".R2.lean"
CHILD_FILE = "proofs/" + TARGET + ".R2.H1.lean"
ROOT_ARTIFACT_COMMIT = "db194e971c4168bfe518a5ab1865578b9015368d"
CHILD_ARTIFACT_COMMIT = "f3ddfa26102486ce6e33cd7726434efef669909d"

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def read_json(path):
    return json.loads(path.read_bytes())

def materialize(work):
    # Match verify.py and the rectangular groups of assemble.py exactly.
    sys.path.insert(0, str(BASE))
    import assemble
    from assemble import grouped
    work.mkdir(parents=True)
    assemble.out = work
    for folder in ("base", "current", "integration"):
        for path in (BASE / folder).glob("*.lean"):
            (work / path.name).write_bytes(path.read_bytes())
    grouped("RectCoordinates", "RectOpen",
        "Compression ActualCauchy QuarticReal LeftRead AtPoint FitChart FittedGeneric "
        "CrossOpen SampleOpen FitNodes JointChord AvoidPoles SlotLift FreeSlots")
    grouped("PairedPaths", "PairedRepair AntiProject",
        "PathProjection PathEntries PathCoker ProjectedArray PathSizes PathFamily PathMaps "
        "PathOutputs PathLift PathConstruction Terminal PathAgreement")
    paired = work / "PairedPaths.lean"
    paired.write_text(paired.read_text().replace("import AntiProject\n",
        "import AntiProject\nset_option synthInstance.maxHeartbeats 260000\n"))
    grouped("ChainCore", "FourierRepair",
        "AntiPrimary AntiShort AntiCorrect AntiSpecialize AntiRank")

def validate_verdict(v, name):
    require(v.get("file") == name and v.get("verdict") == "accepted"
            and v.get("ok") is True and not v.get("errors"),
            "not an accepted official verdict: " + name)
    require(v.get("reason") ==
            "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
            "unexpected kernel verdict: " + name)

def validate_artifacts(ref, files, source, root_art, child_art, version):
    # These are the two exact successful runs, not the experimental compact run.
    r = read_json(root_art / "receipt.json")
    c = read_json(child_art / "receipt.json")
    require(r.get("variant") == "original" and r.get("official_inputs_unmodified") is True
            and r.get("status") == "strict_probe_passed" and r.get("official_submission") is False
            and r.get("research_commit") == ROOT_ARTIFACT_COMMIT
            and r.get("fc_commit") == FC and r.get("lean_version") == version,
            "invalid original-ancestor receipt")
    require(r.get("target") == ROOT_FILE and r.get("checker", {}).get("returncode") == 0
            and r.get("kernel", {}).get("returncode") == 0
            and r.get("axiom_allowlist_ok") is True, "root checker/replay incomplete")
    root_inputs = {**ref["official_inputs"], ROOT_FILE: ref["submission"][ROOT_FILE]}
    require(r.get("inputs") == root_inputs, "root input identity differs")
    for name, git_hash in root_inputs.items():
        require(blob((root_art / "stage" / name).read_bytes()) == git_hash, "root input blob " + name)
    for label in ("checker", "kernel", "axioms"):
        require(sha((root_art / (label + ".log")).read_bytes()) ==
                r[label]["log_sha256"], "root log hash " + label)
    rv = read_json(root_art / "stage" / "verdict.json")
    require(rv == r.get("verdict"), "root verdict mismatch")
    validate_verdict(rv, ROOT_FILE)
    require(c.get("schema") == "friedland-h2-pinned-first-steps-v1"
            and c.get("family") == "rectangular" and c.get("upstream") == ORIGINAL
            and c.get("research_commit") == CHILD_ARTIFACT_COMMIT
            and c.get("fc_commit") == FC and c.get("lean_version") == version
            and c.get("official_inputs") == ref["official_inputs"]
            and c.get("official_submission") is False, "invalid first-child receipt")
    sub = {n: ref["submission"][n] for n in (ROOT_FILE, CHILD_FILE)}
    require(c.get("source_blobs") == sub, "first-child source identity differs")
    for name, git_hash in {**ref["official_inputs"], **sub}.items():
        require(blob((child_art / "stage" / name).read_bytes()) == git_hash, "child input blob " + name)
    for name, git_hash in sub.items():
        require(blob((source / name).read_bytes()) == git_hash and name in files,
                "draft differs from accepted source " + name)
    require(len(c.get("checks", [])) == 1, "unexpected child check count")
    ch = c["checks"][0]
    require(ch.get("file") == CHILD_FILE and ch.get("blob") == sub[CHILD_FILE]
            and ch.get("accepted") is True and ch.get("returncode") == 0,
            "first child not accepted")
    require(sha((child_art / "checker-0.log").read_bytes()) == ch["log_sha256"]
            and sha((child_art / "verdict-0.json").read_bytes()) == ch["verdict_sha256"],
            "first-child log/verdict hash mismatch")
    cv = read_json(child_art / "verdict-0.json")
    require(cv == ch.get("verdict"), "first-child verdict mismatch")
    validate_verdict(cv, CHILD_FILE)
    return {ROOT_FILE: rv, CHILD_FILE: cv}

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("fc", type=Path)
    ap.add_argument("root_artifact", type=Path)
    ap.add_argument("child_artifact", type=Path)
    ap.add_argument("out", type=Path)
    a = ap.parse_args()
    fc, root_art, child_art, out = map(Path.resolve,
        (a.fc, a.root_artifact, a.child_artifact, a.out))
    ref_path = BASE / "partial" / "evidence" / "manifest.json"
    require(blob(ref_path.read_bytes()) == MANIFEST_BLOB, "manifest changed")
    ref = read_json(ref_path)
    require(ref["upstream"] == ORIGINAL and ref["formal_conjectures"] == FC,
            "unexpected dependency pins")
    require(subprocess.check_output(["git", "-C", str(fc), "rev-parse", "HEAD"],
                                    text=True).strip() == FC, "wrong FC commit")
    for n in ("lean-toolchain", "lake-manifest.json"):
        require((fc / n).read_bytes() == subprocess.check_output(
            ["git", "-C", str(fc), "show", "HEAD:" + n]), "modified FC pin " + n)
    env = dict(os.environ, OMA_FC=str(fc), OMA_LINT_MERGED="1",
               LEAN_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    for name in ("OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES", "LEAN_PATH"):
        env.pop(name, None)
    version = subprocess.check_output(["lean", "--version"], cwd=fc,
                                      env=env, text=True).strip()
    require("version 4.33.1," in version, "wrong Lean")
    require(not out.exists(), "fresh output directory required")
    out.mkdir(parents=True)
    upstream = child_art / "stage"
    drafts = out / "drafts"
    receipts = out / "receipts"
    receipts.mkdir()
    for name, git_hash in ref["official_inputs"].items():
        require(blob((upstream / name).read_bytes()) == git_hash, "changed upstream blob " + name)
    with tempfile.TemporaryDirectory() as td:
        work = Path(td) / "source"
        materialize(work)
        route(work, drafts, upstream, read_json(HERE / "route.json"))
    with tempfile.TemporaryDirectory() as td:
        ref, files = prepare(upstream, drafts, Path(td))
    require(len(files) == 26, "unexpected route size")
    previous = validate_artifacts(ref, files, drafts, root_art, child_art, version)
    ext = {n: sha((fc / n).read_bytes()) for n in ("lean-toolchain", "lake-manifest.json")}
    for name, v in previous.items():
        sig = key(dict(official=ref["official_inputs"], pin=ref["upstream"],
                       chain=files[name]["chain"], lean=version, manifest=ext,
                       mode="tools/check.sh full"))
        data = dict(key=sig, file=name, status=0, result=v, hash=key(v))
        (receipts / (sig + ".json")).write_text(json.dumps(data, indent=2) + "\n")
    print("Reused 2 exact official receipts; checking 24 remaining drafts.", flush=True)
    p = subprocess.run([sys.executable, "-B", str(HERE / "full_route.py"),
                        str(upstream), str(drafts), str(receipts)], env=env)
    return p.returncode

if __name__ == "__main__":
    raise SystemExit(main())
