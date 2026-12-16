#!/usr/bin/env python3
"""Plan and replay only the requested H3 Lean dependency closure.

Certificate imports are predicted from their formats, then checked against
the SHA-pinned generated source before each build. No Python computation is
used as a substitute for a Lean proof. A replay is always a clean build.
"""
import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from math import prod
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DATA_IMPORTS = {"GF2Data": "PackedGF2", "GF3Data": "PackedGF3",
                "FastGF2Data": "FastRows", "QuotGF2Data": "PackedQuotient", "RedGF2Data": "PackedReduced", "MixGF2Data":"FactoredMix"}
PATTERN = re.compile(r"^(GF2Data|GF3Data|FastGF2Data|QuotGF2Data|RedGF2Data|MixGF2Data)(\d+)_(\d+)_(\d+)$")
IMPORT = re.compile(r"(?m)^\s*(?:public\s+)?import\s+([\w.]+)")

@dataclass(frozen=True)
class Module:
    path: Path
    requires: tuple
    digest: str
    capsule: str = ""

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def hashes(p):
    return {f: h for h, f in (line.split("  ", 1) for line in p.read_text().splitlines() if line)}

def header(p):
    return tuple(IMPORT.findall(p.read_text()))

def audit_source(p):
    if re.search(r"(?m)^\s*(?:(?:private|public)\s+)?(?:axiom|sorry|admit)\b", p.read_text()):
        raise SystemExit(f"Unapproved assumption or proof gap: {p}")

def catalogue(paths, workstream):
    out = {}
    capsules = {}
    def add(p, req, key, capsule=""):
        n = p.stem
        if n in out:
            raise SystemExit(f"Duplicate module {n}: {p} and {out[n].path}")
        out[n] = Module(p, req, key, capsule)

    def add_sources(folder, omit=(), skip_data=False):
        for p in sorted(folder.rglob("*.lean")):
            if not set(omit).intersection(p.relative_to(folder).parts) and not (skip_data and p.stem.startswith("GF2Data")):
                add(p, header(p), digest(p))

    def add_capsule(name, folder, manifest):
        capsules[name] = folder
        for f, h in hashes(folder/manifest).items():
            if not f.endswith(".lean"):
                continue
            p = folder/f
            if p.is_file() and name != "w2":
                if digest(p) != h:
                    raise SystemExit(f"Checked source changed: {p}")
                add(p, header(p), h)
                continue
            m = PATTERN.fullmatch(p.stem)
            if m is None:
                raise SystemExit(f"Unknown generated source: {p}")
            dep = DATA_IMPORTS[m[1]]
            vol = prod(map(int,m.groups()[1:]))
            if m[1] == "FastGF2Data" and (name == "w3" or vol < 2500):
                dep = "PackedGF2Fast"
            if m[1] == "QuotGF2Data" and name.startswith(("w6","w7")) and (folder/"quotient_render.py").is_file():
                generator = (folder/"quotient_render.py").read_text()
                if "elif a>=9 and a*b*c>=2600:" in generator:
                    if int(m[2]) >= 9 and vol>=2600:
                        dep="QuotRows"
                elif "import QuotRows" in generator and vol>=2500:
                    dep="QuotRows"
            add(p, (dep,), h, name)

    add_sources(paths["base"])
    add_sources(paths["lowmem"])
    add_sources(paths["wave2"],skip_data=True)
    add_capsule("w2", paths["wave2"], "RECONSTRUCTED-SHA256SUMS")
    for i in (3, 4, 5):
        stage = paths[f"wave{i}"]
        add_sources(stage, ("Finite",))
        add_capsule(f"w{i}", stage/"Finite", "SHA256SUMS")
    add_capsule("top79", paths["wave5"]/"Finite"/"top-79", "SHA256SUMS")
    for i, stage in ((6, paths["submission"]), (7, workstream)):
        add_sources(stage, ("Finite",))
        finite = stage/"Finite"
        if finite.is_dir():
            for f in sorted(f for f in finite.rglob("SHA256SUMS") if f.is_file()):
                name = f"w{i}-" + ("direct" if f.parent == finite else str(f.parent.relative_to(finite)).replace("/", "-"))
                add_capsule(name, f.parent, "SHA256SUMS")
    return out, capsules

def order(graph, wanted):
    done, visiting, output = set(), set(), []
    def visit(n):
        if n in done:
            return
        if n in visiting or n not in graph:
            raise SystemExit(f"Invalid local dependency: {n}")
        visiting.add(n)
        for p in graph[n].requires:
            if p in graph:
                visit(p)
            elif p.split('.')[0] not in {"Mathlib","Lean","Std","Batteries","Init","Aesop","Qq"}:
                raise SystemExit(f"Unknown import {p} required by {n}")
        visiting.remove(n)
        done.add(n)
        output.append(n)
    for n in wanted:
        visit(n)
    return output

def invoke(root, *cmd, **kw):
    subprocess.run(cmd, cwd=root, check=True, **kw)

def materialize(names, graph, capsules, cache):
    for group in sorted({graph[n].capsule for n in names} - {""}):
        source = capsules[group]
        dest = cache/group
        dest.mkdir()
        subset = [n for n in names if graph[n].capsule == group]
        if group == "w2":
            code = """
from pathlib import Path
import sys
sys.path.insert(0, sys.argv[1])
from materialize_binary import render, A, B
points={**A,**B}
for stem in sys.argv[3:]:
    dim=tuple(map(int,stem.removeprefix('GF2Data').split('_')))
    (Path(sys.argv[2])/(stem+'.lean')).write_bytes(render(*dim,points[dim]))
"""
            invoke(dest, sys.executable, "-B", "-c", code, str(source), str(dest), *subset)
        else:
            pieces = set()
            for n in subset:
                m = PATTERN.fullmatch(n)
                pfx = "tern-" if m[1] == "GF3Data" else "wit-"
                pieces.add(pfx + "-".join(m.groups()[1:]) + ".json")
            for f in source.iterdir():
                if f.suffix == ".py" or f.name in pieces or f.name == "binary_options.json":
                    shutil.copyfile(f, dest/f.name)
            (dest/"SHA256SUMS").write_text("".join(
                f"{graph[n].digest}  {n}.lean\n" for n in subset))
            if group == "top79" or group.startswith(("w6","w7")):
                for n in subset:
                    m = PATTERN.fullmatch(n)
                    t = m[1].removesuffix("GF2Data")
                    dims = "-".join(m.groups()[1:])
                    if t == "Mix":
                        invoke(dest, sys.executable, "-B", "mix_render.py", dims)
                    elif t == "Fast":
                        invoke(dest, sys.executable, "-B", "fast_render.py", dims)
                    elif t == "Red":
                        invoke(dest, sys.executable, "-B", "quotient_render.py", "R"+dims)
                    else:
                        invoke(dest, sys.executable, "-B", "quotient_render.py", dims)
            else:
                if (dest/"materialize.py").exists():
                    invoke(dest, sys.executable, "-B", "materialize.py")
                invoke(dest, sys.executable, "-B", "materialize_stage.py")
        for n in subset:
            p = dest/(n+".lean")
            audit_source(p)
            if digest(p) != graph[n].digest or header(p) != graph[n].requires:
                raise SystemExit(f"Certificate hash/import disagreement: {n}")

def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", type=Path, default=here.parent)
    for key in ("base","lowmem","wave2","wave3","wave4","wave5","submission"):
        parser.add_argument("--"+key, type=Path)
    parser.add_argument("--root", type=Path, default=here)
    parser.add_argument("--entry", action="append")
    parser.add_argument("--plan", action="store_true", help="Print exact Lean source/digest graph; no generators or Lean")
    parser.add_argument("--mathlib", type=Path)
    parser.add_argument("--check-data", action="store_true", help="Regenerate and hash-check the selected proofs; do not run Lean")
    parser.add_argument("--lock", type=Path)
    args = parser.parse_args()
    paths = {}
    for key, fallback in zip(("base","lowmem","wave2","wave3","wave4","wave5","submission"),
                             ("Lean","LeanLowMemory","LeanWave2","LeanWave3","LeanWave4","LeanWave5","LeanSubmissionCore")):
        paths[key] = (getattr(args,key) or args.paper/fallback).resolve()
    graph, capsules = catalogue(paths,args.root.resolve())
    entries = args.entry or ["SubmissionWave7","KnownShortWave7","KnownFiniteWave7"]
    todo = order(graph, entries)
    for n in todo:
        if not graph[n].capsule:
            audit_source(graph[n].path)
    if args.plan:
        print(json.dumps({"entry":entries,"modules":len(todo),
            "certificates":sum(bool(graph[n].capsule) for n in todo),
            "nodes":[{"name":n,"sha256":graph[n].digest,"local_imports":[p for p in graph[n].requires if p in graph],
                      "generated":graph[n].capsule or None} for n in todo]},indent=2))
        return
    if args.check_data:
        with tempfile.TemporaryDirectory(prefix="lean-h3-data-") as td:
            materialize(todo, graph, capsules, Path(td))
        print(f"PASS {sum(bool(graph[n].capsule) for n in todo)} selected certificate source hashes and headers.")
        return
    if not args.mathlib:
        parser.error("--mathlib is required for replay")
    mathlib = args.mathlib.resolve()
    rev = subprocess.check_output(["git","rev-parse","HEAD"],cwd=mathlib,text=True).strip()
    ver = subprocess.check_output(["lake","env","lean","--version"],cwd=mathlib,text=True).strip()
    if rev != PIN or not ver.startswith("Lean (version 4.33.1,"):
        raise SystemExit(f"Wrong pinned toolchain: {rev} {ver}")
    print(f"{ver}\n{len(todo)} Lean modules; only {sum(bool(graph[n].capsule) for n in todo)} needed generated sources.",flush=True)
    with tempfile.TemporaryDirectory(prefix="lean-h3-route-") as tmp:
        cache = Path(tmp)
        materialize(todo, graph, capsules, cache)
        env = {**os.environ,"LEAN_PATH":tmp}
        peaks = []
        for n in todo:
            m = graph[n]
            p = cache/m.capsule/m.path.name if m.capsule else m.path
            cmd = ["lake","env","lean","-M3072","-j1","-DwarningAsError=true",
                   f"--root={p.parent}","-o",str(cache/(n+".olean")),str(p)]
            if args.lock:
                cmd = ["flock",str(args.lock),*cmd]
            t = time.monotonic()
            print(f"CHECK {n}",flush=True)
            with tempfile.TemporaryFile(mode="w+") as log:
                with subprocess.Popen(cmd,cwd=mathlib,env=env,stdout=log,stderr=log) as proc:
                    _, status, usage = os.wait4(proc.pid,0)
                    proc.returncode = os.waitstatus_to_exitcode(status)
                log.seek(0)
                out = log.read()
            if out:
                print(out.rstrip(),flush=True)
            if proc.returncode or "sorryAx" in out:
                raise SystemExit(f"{n} failed ({proc.returncode})")
            for a in re.findall(r"depends on axioms: \[([^]]*)\]",out):
                if set(q.strip() for q in a.split(",") if q.strip()) - ALLOWED:
                    raise SystemExit(f"Unexpected axiom in {n}: {a}")
            peaks.append(usage.ru_maxrss)
            print(f"PASS {n}, {peaks[-1]/1024:.1f} MiB, {time.monotonic()-t:.2f}s",flush=True)
        print(f"PASS {len(todo)} modules, peak {max(peaks)/1024:.1f} MiB.")

if __name__ == "__main__":
    main()
