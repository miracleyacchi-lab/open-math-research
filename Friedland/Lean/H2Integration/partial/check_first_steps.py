#!/usr/bin/env python3
"""Strict pinned official checker for the next two H2 submission branches.

This stages only original upstream sources and exact submission blobs.
A passed child does not close its parent. A failed check never becomes a receipt.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

BASE = Path(__file__).resolve().parents[1]
PARTIAL = BASE / "partial"
PREFIX = "Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2."
ROOTS = {
    "rectangular": PREFIX + "H2.R1.H2.R2",
    "square": PREFIX + "H1.R1.H2.R1.H2.R2",
}
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MANIFEST_BLOB = "4a370d104ed7be5acc199dc300e1f9c2bb4a265a"
FETCHER_BLOB = "69b2191203f9fc2568de203fea498153f99d2fc8"

def blob(p):
    b = p.read_bytes()
    return hashlib.sha1(f"blob {len(b)}\0".encode() + b).hexdigest()

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)

def head(p):
    return subprocess.check_output(["git", "-C", str(p), "rev-parse", "HEAD"], text=True).strip()

def save(p, data):
    tmp = p.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n")
    tmp.replace(p)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("fc", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--family", choices=ROOTS, required=True)
    ap.add_argument("--upstream", type=Path, required=True,
                    help="Directory of original upstream inputs from a pinned checkout or verified run artifact")
    a = ap.parse_args()
    fc, out = a.fc.resolve(), a.out.resolve()
    manifest, fetcher = PARTIAL / "evidence/manifest.json", PARTIAL / "fetch_pinned.py"
    require(blob(manifest) == MANIFEST_BLOB, "manifest changed")
    require(blob(fetcher) == FETCHER_BLOB, "fetcher changed")
    m = json.loads(manifest.read_text())
    require(m["formal_conjectures"] == FC == head(fc), "wrong formal-conjectures pin")
    for rel in ("lean-toolchain", "lake-manifest.json"):
        expected = subprocess.check_output(["git", "-C", str(fc), "show", "HEAD:" + rel])
        require((fc / rel).read_bytes() == expected, "changed dependency pin " + rel)
    require(not out.exists(), "use a new result directory")
    out.mkdir(parents=True)
    stage = out / "stage"
    stage.mkdir()
    subprocess.run(["python3", "-B", str(fetcher), str(stage), "--checkout", str(a.upstream.resolve())], check=True)
    for p, sha in m["official_inputs"].items():
        require(blob(stage / p) == sha, "official input changed: " + p)
    root = "reductions/" + ROOTS[a.family] + ".lean"
    child = "proofs/" + ROOTS[a.family] + ".H1.lean"
    for p in (root, child):
        src = PARTIAL / p
        require(blob(src) == m["submission"][p], "submission changed: " + p)
        require(src.stat().st_size <= 512 * 1024, "size exceeds cap: " + p)
        (stage / p).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, stage / p)
    env = dict(os.environ, OMA_FC=str(fc), OMA_LINT_MERGED="1",
               LEAN_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    for k in ("OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES", "LEAN_PATH"):
        env.pop(k, None)
    version = subprocess.check_output(["lean", "--version"], cwd=fc, env=env, text=True).strip()
    require("version 4.33.1," in version, "wrong Lean version")
    receipt = {
        "schema": "friedland-h2-pinned-first-steps-v1",
        "family": a.family, "research_commit": head(BASE),
        "upstream": m["upstream"], "fc_commit": FC,
        "lean_version": version, "official_inputs": m["official_inputs"],
        "source_blobs": {p: m["submission"][p] for p in (root, child)},
        "official_submission": False, "checks": [],
    }
    save(out / "receipt.json", receipt)
    # The rectangular root already passed run 49283551427 in the original job.
    # For the rectangular child, the checker still builds that exact root
    # from source. For square the root is checked before its dependent child.
    targets = [child] if a.family == "rectangular" else [root, child]
    for i, p in enumerate(targets):
        verdict = out / f"verdict-{i}.json"
        log = out / f"checker-{i}.log"
        start = time.monotonic()
        with log.open("w") as f:
            r = subprocess.run(["/usr/bin/time", "-v", "bash", "tools/check.sh",
                                p, str(verdict)], cwd=stage, env=env,
                               stdout=f, stderr=subprocess.STDOUT)
        try:
            v = json.loads(verdict.read_text())
        except (OSError, ValueError):
            v = {}
        accepted = (r.returncode == 0 and v.get("file") == p and
                    v.get("verdict") == "accepted" and v.get("ok") is True and
                    not v.get("errors"))
        item = {"file": p, "blob": blob(stage / p), "returncode": r.returncode,
                "accepted": accepted, "verdict": v,
                "wall_seconds": round(time.monotonic() - start, 3),
                "log_sha256": digest(log)}
        if verdict.exists():
            item["verdict_sha256"] = digest(verdict)
        receipt["checks"].append(item)
        save(out / "receipt.json", receipt)
        print(json.dumps(item, ensure_ascii=False), flush=True)
        if not accepted:
            print(log.read_text(errors="replace")[-12000:], flush=True)
            return 1
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
