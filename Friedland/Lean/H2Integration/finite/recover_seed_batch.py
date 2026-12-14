#!/usr/bin/env python3
"""Recover the union of multiple selected square seed closures.

This uses the original archive and exact source digests. It does not replay
all 641 numerical modules, and does not count generated source as a Lean proof.
A fresh build directory is mandatory; existing research work is never changed.
"""
import argparse
import csv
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
ROOT = HERE.parent
REC = ROOT / "records/integration"
CAT = REC / "square_groups"
sys.path.insert(0, str(ROOT))
from offload_pending_numbers import FC, FLAGS, PINS, inventory
from emit_rows import decode
from verify import substitute_pure_heads
from group_cases import ANCHOR, BASE, grouped, formats
from assemble_case import bundle
from expand_numbers import expand
from align_blocks import generate as align
from scatter_rows import compute as scatter_compute, lines as scatter_lines
from restrict_pages import pages as restrict
from legacy import prepare as legacy_prepare

def need(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def load(p):
    return json.loads(p.read_bytes())

def save(p, obj):
    tmp = p.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj, indent=2) + "\n")
    tmp.replace(p)

def call(script, *args):
    subprocess.run([sys.executable, "-B", str(script), *map(str, args)], check=True)

def imp(p):
    return [x for x in re.findall(r"(?m)^import ([\w.]+)", p.read_text())
            if x.split(".")[0] not in ("Lean", "Init", "Std", "Mathlib")]

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("fc", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--case", nargs="+", default=[])
    ap.add_argument("--finish", action="store_true",
                    help="Recover all 61 archived cases and check the original SquareAssembly and ReviewSquare endpoints")
    ap.add_argument("--reuse-shard", type=Path, action="append", default=[])
    ap.add_argument("--reuse-closure", type=Path, action="append", default=[],
                    help="Previous completed or partial recovery artifact")
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args()
    fc, out = a.fc.resolve(), a.out.resolve()
    need(not out.exists(), "fresh work directory required")
    need(subprocess.check_output(["git", "-C", str(fc), "rev-parse", "HEAD"],
                                 text=True).strip() == FC, "wrong formal-conjectures pin")
    for n in ("lean-toolchain", "lake-manifest.json"):
        need((fc/n).read_bytes() == subprocess.check_output(
            ["git", "-C", str(fc), "show", "HEAD:"+n]), "changed "+n)
    modules, _, _ = inventory()
    seeds = load(CAT/"seed_sources.json")
    part = load(CAT/"partition_sources.json")
    keys, _ = formats()
    need(len(keys)==61 and len(set(keys))==61 and set(keys)==set(seeds["cases"]),
         "incorrect original 61-case index")
    if a.finish:
        need(not a.case, "--finish selects the exact entire table; omit --case")
        a.case=[k for k in keys if k!=ANCHOR]
    need(a.case and len(a.case)==len(set(a.case)) and all(k!=ANCHOR and k in seeds["cases"] for k in a.case),
         "invalid case list")
    names = {k:"SeedGroup"+str(keys.index(k)) for k in a.case}
    needed = set().union(*(set(seeds["cases"][k]["imports"]) for k in [ANCHOR,*a.case]))
    needed -= {"PanelSound", BASE}
    need(needed <= set(modules), "unexpected direct imports")
    work, rows, empty = [out/x for x in ("project", "numbers", "empty")]
    for p in (work, rows, empty):
        p.mkdir(parents=True)
    report = dict(scope="selected research seed; not official H2 acceptance",
                  targets=a.case, anchor=ANCHOR, fc=FC, flags=FLAGS, source_ready=False,
                  finish_requested=a.finish, endpoint_kernel_accepted=False, upstream_checked=False,
                  direct_imports=sorted(needed), checked={}, reused={}, failures={}, blocked={}, cases={})
    receipt = out/"receipt.json"
    save(receipt, report)

    # Same project source preparation as verify.py's sparse-grid, pure-head route.
    for folder in ("base", "current", "integration"):
        for f in (ROOT/folder).glob("*.lean"):
            shutil.copyfile(f, work/f.name)
    call(ROOT/"assemble.py", work)
    call(HERE/"sparse_grid.py", work)
    legacy_prepare(work)
    f = work/"Legacy66.lean"
    text = substitute_pure_heads(f.read_text())
    text, n = re.subn(r"(?m)^import Grid(7|9|11)$", r"import SparseGrid\1", text)
    text, k = re.subn(r"\.GridAnchor(7|9|11)\.square", r".SparseCell\1.square", text)
    need(n == k == 3, "legacy grid anchors changed")
    f.write_text(text)

    # These three declarations were archived under development, not integration.
    # Admit exactly the archived source bytes; never copy other trial modules.
    for module in ("WeightProof", "SeedRecord", "SeedClosing"):
        p = ROOT/"development"/(module+".lean")
        need(p.is_file() and sha(p) == seeds["inputs"][module],
             "archived shared source mismatch "+module)
        shutil.copyfile(p, work/p.name)
    for module in ("Square61", "PanelSound"):
        need(sha(work/(module+".lean")) == seeds["inputs"][module],
             "archived project source mismatch "+module)

    # Preserve the archived page packing. Generate source pages, not Lean objects.
    with (HERE/"pending61.csv").open() as fd:
        order = [r["a"]+"_"+r["m"] for r in csv.DictReader(fd)]
    need(len(order) == len(set(order)) == 61, "bad case order")
    call(HERE/"emit_rows.py", rows, "--case", ANCHOR, "--kind", "block", "border", "core",
         "--prefix", "Units8", "--limit", 150000)
    call(HERE/"emit_rows.py", rows, "--case", *[k for k in order if k != ANCHOR],
         "--kind", "block", "--prefix", "OtherBlocks", "--limit", 215000)
    numeric_pages = load(REC/"numeric61.json")["pages"]
    marked_pages = load(REC/"marked61.json")["pages"]
    scattered = load(REC/"scatter61.json")["pages"]
    restricted = load(REC/"restricted_lean.json")["checks"]
    t = load(HERE/"templates61.json")
    c = load(HERE/"core61.json")
    scatter_manifest = {}
    # Only regenerate alignment/scatter pages needed by these two cases.
    for prefix in ("Units8", "OtherBlocks"):
        for base, info in load(rows/(prefix+".json")).items():
            need(sha(rows/(base+".lean")) == numeric_pages[base]["source"], "numeric page "+base)
            head = "Scatter"+base
            wanted = {n for n in needed if n == head or n.startswith(head+"_")}
            if not wanted:
                continue
            need(align(rows, base, t, c) is not None, "missing alignment "+base)
            need(sha(rows/("Align"+base+".lean")) == marked_pages["Align"+base]["source"],
                 "alignment mismatch "+base)
            parent = (rows/(base+".lean")).read_text()
            raw = []
            cached_key, blocks = None, None
            for key, unit, *_ in info["units"]:
                if not unit.startswith("d"):
                    continue
                if cached_key != key:
                    blocks = scatter_compute(key, decode(t[key]), decode(c[key]))
                    cached_key = key
                b = blocks[int(unit[1:])]
                s = scatter_lines(key, b, parent)
                s = s.replace("rowLabel0", "(fun r:Eqn %d %d %d => match r.2 with | .inl j => j.val | .inr _ => r.1.val)"
                              % tuple(b[1][f] for f in ("a","h","k")))
                raw.append(s)
            groups = [[]]
            for s in raw:
                if sum(len(x.encode()) for x in groups[-1])+len(s.encode()) > 435000:
                    groups.append([])
                groups[-1].append(s)
            header = ("import RectRows\nimport Align"+base+
                "\nnamespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark\n"
                "open Friedland.Word.Numeric\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 8000\n")
            for i, group in enumerate(groups):
                tag = head+("_"+str(i) if len(groups)>1 else "")
                if tag not in wanted:
                    continue
                p = rows/(tag+".lean")
                p.write_text(header+"".join(group)+"end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark\n")
                need(sha(p) == scattered[tag]["source"], "scatter page mismatch "+tag)
                scatter_manifest[tag] = {"source": sha(p)}
            need(wanted <= set(scatter_manifest), "missing required scatter page")
    save(rows/"Scatter.json", scatter_manifest)
    restrict_manifest = restrict([ANCHOR, *a.case], rows, 225000)
    for n, v in restrict_manifest.items():
        need(v["source"] == restricted[n]["source"] == sha(rows/(n+".lean")), "restriction mismatch "+n)
    save(rows/"Restrict.json", restrict_manifest)
    missing = {n for n in needed if not (rows/(n+".lean")).is_file()}
    if missing:
        expand(CAT/"seed_sources.json", empty, rows, CAT/"number_sources.json", missing)
    for n in needed:
        p = rows/(n+".lean")
        need(sha(p) == modules[n]["source"] and p.stat().st_size == modules[n]["bytes"],
             "direct import differs from catalog "+n)

    # Compare both assembled sources with the archived complete/partitioned case.
    anchor = bundle(work, ANCHOR, rows)
    f = work/(BASE+".lean")
    f.write_text(anchor)
    need(sha(f) == seeds["cases"][ANCHOR]["source"], "anchor source changed")
    generated = {}
    for k,name in names.items():
        g = work/(name+".lean")
        g.write_text(grouped(work, rows, [k], partition=True))
        need(sha(g) == part["cases"][k]["source"] and
             g.stat().st_size == part["cases"][k]["bytes"], "partitioned seed source changed "+k)
        generated[name] = sha(g)
    expected = {n: v["source_sha256"] for n,v in load(REC/"checked.json")["modules"].items()}
    for book in (numeric_pages, marked_pages, scattered, restricted, modules):
        for n,v in book.items():
            need(n not in expected or expected[n] == v["source"], "conflicting catalog "+n)
            expected[n] = v["source"]
    expected[BASE] = sha(f)
    expected.update(generated)
    roots=list(names.values())
    if a.finish:
        # Use the pre-existing endpoint verbatim, not a new conditional theorem.
        # Git blob checks bind the two files to the original audited project.
        pins={"SquareAssembly":"b368ee0783312ae8004a3e822b62a552b561c57a",
              "ReviewSquare":"442e7ec455c769be0e5c46434deb250ba52b5e81"}
        for module, blob in pins.items():
            data=(CAT/(module+".lean")).read_bytes()
            actual=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
            need(actual==blob, "archived endpoint source mismatch "+module)
            p=work/(module+".lean")
            p.write_bytes(data)
            expected[module]=sha(p)
        imports=[BASE if k==ANCHOR else names[k] for k in keys]
        need(imp(work/"SquareAssembly.lean")==imports, "incorrect endpoint import order")
        need(imp(work/"ReviewSquare.lean")==["SquareAssembly"], "incorrect official comparison import")
        roots=["ReviewSquare"]
    # Discover the precise dependency closure without loading unrelated cases.
    order = []
    seen, active = set(), set()
    def locate(n):
        p = work/(n+".lean")
        return p if p.is_file() else rows/(n+".lean")
    def visit(n):
        if n in seen: return
        need(n not in active, "cyclic import "+n)
        active.add(n)
        p = locate(n)
        need(n in expected and p.is_file() and sha(p) == expected[n],
             "unmatched source dependency "+n)
        for dep in imp(p): visit(dep)
        active.remove(n)
        seen.add(n)
        order.append(n)
    for name in roots: visit(name)
    report["source_ready"] = True
    report["closure"] = {n: expected[n] for n in order}
    report["closure_count"] = len(order)
    report["case_modules"] = names
    save(receipt, report)
    print("Exact selected seed closure:", len(order), "modules; direct imports", len(needed), flush=True)
    if not a.check: return 0

    env = dict(os.environ, LEAN_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
               OMP_NUM_THREADS="1", MKL_NUM_THREADS="1")
    external = [str((fc/p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
    need(external, "invoke via lake env")
    env["LEAN_PATH"] = os.pathsep.join([str(work),str(rows),*external])
    version = subprocess.check_output(["lean","--version"],cwd=fc,env=env,text=True).strip()
    need("version 4.33.1," in version, "wrong Lean version")
    report["lean"] = version
    cached = {}
    def offer(n, r, folder, deps):
        if n not in expected or r.get("source")!=expected[n]:
            return
        if r.get("lean",{}).get("returncode")!=0 or r.get("kernel",{}).get("returncode")!=0:
            return
        cached.setdefault(n,[]).append((r,folder,deps))
    for location in a.reuse_shard:
        cache=location.resolve()
        rec=load(cache/"receipt.json")
        need(rec["fc"]==FC and rec["flags"]==FLAGS and rec["pins"]==PINS and rec["lean"]==version,
             "incompatible numerical archive")
        need(rec["shards"]==6 and 0<=rec["shard"]<6 and set(rec["results"])<=set(rec["selected"]),
             "unexpected shard")
        archive={**rec["helpers"],**rec["results"]}
        for n,r in archive.items():
            if r.get("passed") is not True: continue
            deps={d:archive[d]["olean"] for d in r["imports"]}
            offer(n,r,cache/"work",deps)
    for location in a.reuse_closure:
        cache=location.resolve()
        rec=load(cache/"receipt.json")
        need(rec["fc"]==FC and rec["flags"]==FLAGS and rec.get("lean")==version
             and rec.get("source_ready") is True, "incompatible closure archive")
        for field in ("checked","reused"):
            for n,r in rec[field].items():
                need(rec["closure"].get(n)==r["source"], "unbound cached source "+n)
                folder=next((cache/f for f in ("project","numbers") if (cache/f/(n+".lean")).is_file()),None)
                need(folder is not None and sha(folder/(n+".lean"))==r["source"],"missing cached source "+n)
                offer(n,r,folder,r["dependencies"])
    def run_phase(cmd, cwd, log, seconds):
        start = time.monotonic()
        with log.open("w") as fd:
            r = subprocess.run(["timeout","--kill-after=30s",str(seconds),*cmd],
                               cwd=cwd,env=env,stdout=fd,stderr=subprocess.STDOUT)
        return dict(returncode=r.returncode, seconds=round(time.monotonic()-start,3), sha256=sha(log))
    for n in order:
        p = locate(n); folder = p.parent
        obj, log, kernel = [p.with_suffix(x) for x in (".olean",".log",".kernel")]
        deps = imp(p)
        bad = [d for d in deps if d not in report["checked"] and d not in report["reused"]]
        if bad:
            report["blocked"][n] = bad
            save(receipt, report)
            continue
        dependencies = {d: sha(locate(d).with_suffix(".olean")) for d in deps}
        result = {"source":sha(p),"dependencies":dependencies}
        match = next(((r,src) for r,src,olddeps in cached.get(n,[])
                      if olddeps==dependencies and r["source"]==sha(p)),None)
        if match is not None:
            r,src = match
            for dst,h in [(obj,r["olean"]),(log,r["lean"]["sha256"]),(kernel,r["kernel"]["sha256"])]:
                q = src/dst.name
                need(sha(q) == h, "cached object/log mismatch "+dst.name)
                shutil.copyfile(q,dst)
            need(r["lean"]["returncode"] == r["kernel"]["returncode"] == 0, "failed cached phase")
            result["olean"] = sha(obj)
            result["lean"], result["kernel"] = r["lean"],r["kernel"]
            if "#print axioms " in p.read_text():
                result["audit"] = run_phase([sys.executable,"-B",str(ROOT/"audit.py"),p.name,log.name],
                                            folder,p.with_suffix(".audit"),120)
                need(result["audit"]["returncode"]==0, "cached axiom audit failed "+n)
            report["reused"][n] = result
        else:
            print("Build",n,flush=True)
            result["lean"] = run_phase(["lean",*FLAGS,"-o",obj.name,p.name],folder,log,1800)
            if result["lean"]["returncode"] != 0:
                report["failures"][n] = result;save(receipt,report);continue
            result["olean"] = sha(obj)
            if "#print axioms " in p.read_text():
                result["audit"] = run_phase([sys.executable,"-B",str(ROOT/"audit.py"),p.name,log.name],
                                            folder,p.with_suffix(".audit"),120)
                if result["audit"]["returncode"] != 0:
                    report["failures"][n]=result;save(receipt,report);continue
            print("Kernel",n,flush=True)
            result["kernel"] = run_phase(["leanchecker",n],folder,kernel,1800)
            if result["kernel"]["returncode"] != 0:
                report["failures"][n]=result;save(receipt,report);continue
            need(sha(p)==result["source"] and sha(obj)==result["olean"], "changed checked bytes")
            report["checked"][n] = result
        if n in needed:
            p.with_suffix(".ok").write_text("".join(sha(q)+"  "+q.name+"\n" for q in (p,obj,log)))
        # Persist exact per-case state even if a later check times out.
        accepted=set(report["checked"])|set(report["reused"])
        report["cases"]={k:{"module":m,"kernel_accepted":m in accepted}
                         for k,m in {ANCHOR:BASE,**names}.items()}
        save(receipt, report)
    accepted=set(report["checked"])|set(report["reused"])
    need(accepted.isdisjoint(report["failures"]) and accepted.isdisjoint(report["blocked"]),
         "inconsistent verification accounting")
    report["cases"]={k:{"module":n,"kernel_accepted":n in accepted}
                     for k,n in {ANCHOR:BASE,**names}.items()}
    report["case_kernel_accepted"]=all(v["kernel_accepted"] for v in report["cases"].values())
    if a.finish and {"SquareAssembly","ReviewSquare"}<=accepted:
        need(len(report["cases"])==61 and report["case_kernel_accepted"]
             and len(accepted)==len(order), "incomplete final closure")
        need((work/"ReviewSquare.log").read_text().count("OMA guard: ok")==1,
             "missing exact official H2 statement guard")
        report["endpoint_kernel_accepted"]=True
    save(receipt,report)
    print("Independent integration results:",report["cases"],flush=True)
    print("Original square H2 endpoint kernel checked:",report["endpoint_kernel_accepted"],flush=True)
    return 0 if (report["case_kernel_accepted"] and len(accepted)==len(order)
                 and (not a.finish or report["endpoint_kernel_accepted"])) else 1

if __name__ == "__main__":
    if not __debug__: raise RuntimeError("Assertions required")
    raise SystemExit(main())
