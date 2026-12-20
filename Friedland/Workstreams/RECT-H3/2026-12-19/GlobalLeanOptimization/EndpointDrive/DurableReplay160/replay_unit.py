#!/usr/bin/env python3
"""Seal one new Lean replay, or restore an exact local sealed replay."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PIN = "Lean (version 4.33.1,"

def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def invoke(argv, cwd, env, log, timeout):
    start = time.monotonic()
    with log.open("wb") as f:
        try:
            rc = subprocess.run(argv, cwd=cwd, env=env, stdout=f,
                                stderr=subprocess.STDOUT, timeout=timeout).returncode
        except subprocess.TimeoutExpired:
            rc = 124
    return {"argv": argv, "exit": rc, "seconds": round(time.monotonic()-start, 3)}

def mem_available():
    return int(next(line.split()[1] for line in Path("/proc/meminfo").read_text().splitlines()
                    if line.startswith("MemAvailable:")))

def install(artifact, target):
    fd, temp = tempfile.mkstemp(dir=target.parent)
    os.close(fd)
    try:
        shutil.copyfile(artifact, temp)
        os.replace(temp, target)
    finally:
        Path(temp).unlink(missing_ok=True)

def main():
    p = argparse.ArgumentParser()
    for k in ("project", "source", "objects", "store", "lock", "recipe"):
        p.add_argument("--"+k, required=True, type=Path)
    p.add_argument("--input", action="append", default=[], type=Path,
                   help="Repeat for every additional input and local import artefact.")
    p.add_argument("--decl", action="append", required=True)
    p.add_argument("--timeout", type=int, default=130)
    p.add_argument("--position", required=True)
    a = p.parse_args()
    a.project, a.source, a.objects, a.store, a.lock = [x.resolve() for x in
        (a.project, a.source, a.objects, a.store, a.lock)]
    n = a.source.stem
    for s in [n, *a.decl]:
        if not s or not all(ch.isalnum() or ch in "._'₀₁₂₃₄₅₆₇₈₉" for ch in s):
            raise SystemExit(f"Unsafe or unsupported Lean identifier: {s}")
    if len(set(a.decl)) != len(a.decl):
        raise SystemExit("duplicate audit declaration")
    a.objects.mkdir(parents=True, exist_ok=True)
    a.store.mkdir(parents=True, exist_ok=True)
    a.lock.parent.mkdir(parents=True, exist_ok=True)
    if len({f.name for f in a.input}) != len(a.input):
        raise SystemExit("input basenames must be unique")
    version = subprocess.check_output(["lean","--version"], text=True).strip()
    if not version.startswith(PIN): raise SystemExit(version)
    key = {"version": version, "lake_manifest": sha(a.project/"lake-manifest.json"),
           "lean_toolchain": sha(a.project/"lean-toolchain"), "module": n,
           "source": sha(a.source), "inputs": {f.name:sha(f) for f in a.input},
           "recipe": sha(a.recipe), "decls": a.decl, "position": a.position,
           "runner": sha(Path(__file__))}
    digest = hashlib.sha256(json.dumps(key, sort_keys=True).encode()).hexdigest()
    final = a.store / (n + "-" + digest)
    env = dict(os.environ)
    with a.lock.open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if final.exists():
            data = json.loads((final/"receipt.json").read_text())
            if data["kind"] != "raw-pass" or data["key"] != key:
                raise SystemExit("checkpoint identity mismatch")
            files = {str(f.relative_to(final)) for f in final.rglob("*") if f.is_file()}
            if files != set(data["sha256"]) | {"receipt.json"}:
                raise SystemExit("checkpoint file list mismatch")
            for f, h in data["sha256"].items():
                if sha(final/f) != h: raise SystemExit(f"checkpoint damaged: {f}")
            install(final/f"{n}.olean", a.objects/f"{n}.olean")
            print("restored", final)
            return
        while mem_available() < 4450000: time.sleep(5)
        stage = Path(tempfile.mkdtemp(prefix=n+"-", dir=a.store))
        shutil.copyfile(a.source, stage/a.source.name)
        shutil.copyfile(a.recipe, stage/"regenerate.txt")
        shutil.copyfile(a.project/"lake-manifest.json", stage/"lake-manifest.json")
        shutil.copyfile(a.project/"lean-toolchain", stage/"lean-toolchain")
        (stage/"inputs").mkdir()
        for f in a.input: shutil.copyfile(f, stage/"inputs"/f.name)
        env["LEAN_PATH"] = os.pathsep.join([str(stage),str(a.objects),env.get("LEAN_PATH","")])
        lean = ["lean","-j1","-M3350","-DwarningAsError=true"]
        strict = invoke([*lean, "-o", f"{n}.olean", f"{n}.lean"], stage, env,
                        stage/"strict.log", a.timeout)
        if strict["exit"]: raise SystemExit(f"strict failed; partial evidence: {stage}")
        audit = stage/"AxiomAudit.lean"
        audit.write_text(f"import {n}\n" + "".join(f"#print axioms {d}\n" for d in a.decl))
        axioms = invoke([*lean,audit.name],stage,env,stage/"axioms.log",a.timeout)
        output = (stage/"axioms.log").read_text()
        for d in a.decl:
            matches = re.findall(r"^'"+re.escape(d)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                                 output,re.M)
            if len(matches) != 1 or set(filter(None, (s.strip() for s in matches[0].split(",")))) - ALLOWED:
                raise SystemExit(f"bad axiom evidence for {d}: {stage}")
        if axioms["exit"]: raise SystemExit(f"axiom audit failed: {stage}")
        kernel = invoke(["leanchecker","-v",n],stage,env,stage/"kernel.log",a.timeout)
        if kernel["exit"]: raise SystemExit(f"independent checker failed: {stage}")
        hashes = {str(f.relative_to(stage)):sha(f) for f in sorted(stage.rglob("*")) if f.is_file()}
        (stage/"receipt.json").write_text(json.dumps({"kind":"raw-pass", "key":key,
            "strict":strict,"axioms":axioms,"kernel":kernel,"sha256":hashes},
            ensure_ascii=False,indent=2)+"\n")
        stage.rename(final)
        install(final/f"{n}.olean",a.objects/f"{n}.olean")
        print("sealed", final)

if __name__ == "__main__":
    main()
