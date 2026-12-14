#!/usr/bin/env python3
"""Fresh, strict replay of only the 75 outstanding compact-square numerical imports.

Reconstruct exact archived bytes. Do not turn old receipts into new checks.
Artifacts contain source, objects, audits, and independent kernel logs.
Numerical replay is not the 61-case assembly or official H2 acceptance.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
RECORDS = BASE / "records/integration"
CAT = RECORDS / "square_groups"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
FLAGS = ["-j1", "-DElab.async=false", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
PINS = {
    "number_sources.json": "73b64580bfd90232e36b4d92438b07444427d63c",
    "number_receipts.json": "96250eba86d399729b5772a42fe2bd942d57ce76",
    "combined.json": "ac8a420038bd634e832b2f9f2f66d9941b815c70",
    "seed_sources.json": "35c8688f96fd8bd2342b544700f6d56d19ed1cd0",
    "case_receipts.json": "4d62e679cab61c349ccd90d91018a211346c8e02",
}
def require(ok, why):
    if not ok:
        raise RuntimeError(why)

def blob(p):
    b = p.read_bytes()
    return hashlib.sha1(f"blob {len(b)}\0".encode() + b).hexdigest()

def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def load(p):
    return json.loads(p.read_bytes())

def save(p, d):
    t = p.with_suffix(".tmp")
    t.write_text(json.dumps(d, indent=2) + "\n")
    t.replace(p)

def inventory():
    for name, h in PINS.items():
        require(blob(CAT / name) == h, "changed baseline " + name)
    n, r, c, s, cases = [load(CAT / k) for k in PINS]
    require(n["count"] == len(n["modules"]) == 641, "unexpected catalog")
    require(r["sources"] == c["source_catalog"] == sha(CAT / "number_sources.json")
            and n["plan"] == sha(CAT / "seed_sources.json")
            and c["standard"] == sha(CAT / "number_receipts.json"),
            "catalog/receipt hash mismatch")
    require(not set(r["verified"]) & set(c["selected"]), "duplicate alternative")
    verified = set(r["verified"]) | set(c["selected"])
    pending = set(c["pending"])
    require(len(verified) == c["verified"] == 566 and len(pending) == 75
            and not verified & pending and verified | pending == set(n["modules"]),
            "bad 566/75 partition")
    done = {k for v in cases["modules"].values() for k in v["cases"]}
    require(len(done) == 3 and len(s["cases"]) == 61, "case inventory changed")
    ready = [k for k, v in s["cases"].items()
             if k not in done and set(v["imports"]) - {"Bundle8_33", "PanelSound"} <= verified]
    require(len(ready) == 40, "unexpected ready-case count")
    return n["modules"], pending, sorted(ready, key=lambda k: s["cases"][k]["bytes"])

def partition(mods, pending, shards):
    groups = {}
    for name in pending:
        m = re.fullmatch(r"(?:Check)?(?:Product|Unit)(\d+_\d+)_.+", name)
        require(m is not None, "unsupported pending module " + name)
        groups.setdefault(m[1], []).append(name)
    bins = [[] for _ in range(shards)]
    loads = [0] * shards
    for _, names in sorted(groups.items(),
                           key=lambda kv: (-sum(mods[n]["bytes"] for n in kv[1]), kv[0])):
        j = min(range(shards), key=lambda i: (loads[i], i))
        bins[j].extend(sorted(names, key=lambda n: (mods[n]["bytes"], n)))
        loads[j] += sum(mods[n]["bytes"] for n in names)
    require(set().union(*map(set, bins)) == pending and sum(map(len, bins)) == len(pending),
            "invalid shard partition")
    return bins

def run_logged(cmd, cwd, env, log, seconds):
    start = time.monotonic()
    with log.open("w") as f:
        p = subprocess.run(["timeout", "--kill-after=30s", str(seconds), *cmd],
                           cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT)
    return dict(returncode=p.returncode, seconds=round(time.monotonic()-start, 3),
                sha256=sha(log))

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("fc", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--shard", type=int, required=True)
    ap.add_argument("--shards", type=int, default=6)
    ap.add_argument("--seconds", type=int, default=1500)
    a = ap.parse_args()
    fc, out = a.fc.resolve(), a.out.resolve()
    require(0 <= a.shard < a.shards <= 16, "bad shard")
    require(60 <= a.seconds <= 3600, "bad timeout")
    require(subprocess.check_output(["git", "-C", str(fc), "rev-parse", "HEAD"],
                                    text=True).strip() == FC, "wrong FC pin")
    for p in ("lean-toolchain", "lake-manifest.json"):
        require((fc / p).read_bytes() == subprocess.check_output(
            ["git", "-C", str(fc), "show", "HEAD:" + p]), "modified " + p)
    mods, pending, ready = inventory()
    selected = partition(mods, pending, a.shards)[a.shard]
    require(selected, "empty shard")
    require(not out.exists(), "fresh output required")
    out.mkdir(parents=True)
    src, work, empty = (out / x for x in ("source", "work", "empty"))
    work.mkdir()
    empty.mkdir()
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", LEAN_NUM_THREADS="1",
               OMP_NUM_THREADS="1", MKL_NUM_THREADS="1")
    # Run via lake env so the pinned Mathlib package paths are available.
    external = [str((fc / p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    require(external, "invoke with lake env")
    env["LEAN_PATH"] = os.pathsep.join([str(work), *external])
    version = subprocess.check_output(["lean", "--version"], cwd=fc,
                                      env=env, text=True).strip()
    require("version 4.33.1," in version, "wrong Lean version")
    checked = load(RECORDS / "checked.json")
    report = dict(scope="new numeric kernel replays only", fc=FC, lean=version, flags=FLAGS,
                  pins=PINS, shard=a.shard, shards=a.shards, selected=selected,
                  baseline_verified=566, pending_before=75, ready_before=ready,
                  helpers={}, results={})
    save(out / "receipt.json", report)
    from expand_numbers import expand
    expand(CAT / "seed_sources.json", empty, src, CAT / "number_sources.json", selected)
    for n in selected:
        f = src / (n + ".lean")
        require(sha(f) == mods[n]["source"] and f.stat().st_size == mods[n]["bytes"],
                "not exact numerical source " + n)
    building = set()
    def helper(name):
        if name in report["helpers"]:
            return
        require(name not in building, "local import cycle")
        building.add(name)
        candidates = [BASE / d / (name + ".lean") for d in ("base", "current", "integration")]
        p = next((p for p in reversed(candidates) if p.is_file()), None)
        require(p is not None, "missing helper " + name)
        old = checked["modules"][name]
        require(old["leanchecker"] and old["source_sha256"] == sha(p),
                "helper source not bound to prior audited source " + name)
        f = work / p.name
        shutil.copyfile(p, f)
        for d in imports(f):
            helper(d)
        result = check(name, f, max(a.seconds, 1800))
        require(result["passed"], "helper failed " + name)
        report["helpers"][name] = result
        building.remove(name)
        save(out / "receipt.json", report)
    def imports(f):
        return [x for x in re.findall(r"(?m)^import ([\w.]+)", f.read_text())
                if x.split(".")[0] not in ("Lean", "Mathlib", "Std", "Init")]
    def check(name, f, limit):
        obj = work / (name + ".olean")
        log = work / (name + ".log")
        replay = work / (name + ".kernel")
        start_hash = sha(f)
        result = dict(source=start_hash, imports=imports(f), passed=False)
        result["lean"] = run_logged(["lean", *FLAGS, "-o", obj.name, f.name],
                                    work, env, log, limit)
        if result["lean"]["returncode"] != 0:
            return result
        require(sha(f) == start_hash and obj.is_file(), "changed input")
        result["olean"] = sha(obj)
        if re.search(r"(?m)^#print axioms ", f.read_text()):
            result["audit"] = run_logged([sys.executable, "-B", str(BASE / "audit.py"),
                                          f.name, log.name], work, env,
                                         work / (name + ".audit"), 120)
            if result["audit"]["returncode"] != 0:
                return result
        else:
            # All directly checked numeric modules must print declaration-specific axioms.
            require(name not in selected, "missing numeric axiom report " + name)
        result["kernel"] = run_logged(["leanchecker", name], work, env, replay, limit)
        result["passed"] = (result["kernel"]["returncode"] == 0
                            and sha(f) == start_hash and sha(obj) == result["olean"])
        if result["passed"] and name in selected:
            (work / (name + ".ok")).write_text("".join(
                sha(t) + "  " + t.name + "\n" for t in (f, obj, log)))
        return result
    for name in selected:
        f = work / (name + ".lean")
        shutil.copyfile(src / f.name, f)
        for dep in imports(f):
            helper(dep)
        result = check(name, f, a.seconds)
        report["results"][name] = result
        save(out / "receipt.json", report)
        print(name, "PASS" if result["passed"] else "PENDING", flush=True)
    count = sum(r["passed"] for r in report["results"].values())
    print("New numeric kernel passes", count, "of", len(selected), flush=True)
    return 0 if count == len(selected) else 1

if __name__ == "__main__":
    raise SystemExit(main())
