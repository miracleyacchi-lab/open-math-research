#!/usr/bin/env python3
"""Plan the exact final replay without compiling or modifying a proof.

This is a conservative offline gate, NOT a Lean kernel verdict. It follows
the existing recover_seed_batch.py candidate ordering (shards then closures)
and verifies source, object, lean/kernel logs and dependency hashes against
a successful source-only preflight. The final pinned driver must still
verify its environment, numerical pins, audit logs and kernel endpoints.
"""
import argparse, hashlib, json, re, zipfile
from pathlib import Path
from collections import defaultdict

ENDPOINTS={"SquareAssembly","ReviewSquare"}
sha=lambda b:hashlib.sha256(b).hexdigest()
def filehash(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def need(ok,msg):
    if not ok:raise ValueError(msg)
def json_read(z,n):return json.loads(z.read(n))
def imports(src):
    return [x for x in re.findall(r"(?m)^import ([\w.]+)",src.decode())
            if x.split(".")[0] not in ("Lean","Init","Std","Mathlib")]

def collect(z,a,expected,source,options,versions):
    names=z.namelist();need(len(names)==len(set(names)),"duplicate ZIP member")
    members=set(names)
    r=json_read(z,"receipt.json")
    need(r["fc"]==source["fc"] and r["flags"]==source["flags"],f"toolchain/flags {a['id']}")
    version=r["lean"];need("version 4.33.1," in version,f"Lean version {a['id']}")
    versions.add(version);need(len(versions)==1,"non-identical Lean version strings")
    if a["kind"]=="numerical_shard":
        need(r["shards"]==6 and 0<=r["shard"]<6 and set(r["results"])<=set(r["selected"]),"bad shard")
        archive={**r["helpers"],**r["results"]}
        rows=((n,v,{d:archive[d]["olean"] for d in v["imports"]},["work"])
              for n,v in archive.items() if v.get("passed") is True)
    else:
        need(r.get("source_ready") is True,f"source not ready {a['id']}")
        for field in ("checked","reused"):
            need(all(r["closure"].get(n)==v["source"] for n,v in r[field].items()),"unbound receipt source")
        rows=((n,v,v["dependencies"],["project","numbers"])
              for field in ("checked","reused") for n,v in r[field].items())
    for name,v,deps,folders in rows:
        if expected.get(name)!=v.get("source"):continue
        if v.get("lean",{}).get("returncode")!=0 or v.get("kernel",{}).get("returncode")!=0:continue
        need(re.fullmatch(r"[\w.]+",name) and ".." not in name,"unsafe module")
        pref=[f"{folder}/{name}" for folder in folders if f"{folder}/{name}.lean" in members]
        need(len(pref)==1,f"missing/conflicting source {a['id']} {name}")
        p=pref[0];raw=z.read(p+".lean")
        need(sha(raw)==v["source"] and set(imports(raw))==set(deps),f"source/import mismatch {a['id']} {name}")
        for suffix,h in ((".olean",v["olean"]),(".log",v["lean"]["sha256"]),(".kernel",v["kernel"]["sha256"])):
            need(sha(z.read(p+suffix))==h,f"bad receipt file {a['id']} {p+suffix}")
        if "audit" in v:
            need(v["audit"]["returncode"]==0 and sha(z.read(p+".audit"))==v["audit"]["sha256"],f"bad audit file {a['id']} {name}")
        options[name].append((dict(deps),v["olean"],a["id"]))

def plan(source,inventory,archives):
    expected=source["closure"]
    need(source["source_ready"] and source["finish_requested"] and not source["endpoint_kernel_accepted"],"expected source-only preflight")
    need(source["closure_count"]==len(expected) and len(source["case_modules"])==60 and ENDPOINTS<=expected.keys(),"incorrect source closure")
    artifacts=inventory["artifacts"];need(len({a["id"] for a in artifacts})==len(artifacts),"duplicate artifact ID")
    byhash={a["sha256"]:a for a in artifacts};need(len(byhash)==len(artifacts),"duplicate artifact digest")
    present={}
    for p in sorted(archives.glob("*.zip")):
        h=filehash(p)
        if h in byhash:present[byhash[h]["id"]]=p
    options=defaultdict(list);versions=set()
    ordered=sorted(artifacts,key=lambda a:a["kind"]!="numerical_shard")
    for a in ordered:
        if a["id"] not in present:continue
        with zipfile.ZipFile(present[a["id"]]) as z:collect(z,a,expected,source,options,versions)
    accepted={};chosen={}
    # JSON insertion order is dependency-first in the pinned source driver.
    for name in expected:
        for deps,h,aid in options[name]:
            if all(accepted.get(d)==obj for d,obj in deps.items()):
                accepted[name]=h;chosen[name]=aid;break
    missing=[n for n in expected if n not in accepted]
    absent=[a["id"] for a in artifacts if a["id"] not in present]
    ready=not absent and set(missing)<=ENDPOINTS
    return {"status":"READY_FOR_ENDPOINT_REPLAY" if ready else "NOT_READY",
            "source_closure_modules":len(expected),"candidate_archives":len(artifacts),
            "present_archives":len(present),"absent_artifacts":absent,
            "source_hash_matched_modules":sum(bool(v) for v in options.values()),
            "dependency_hash_closed_modules":len(accepted),
            "missing_modules":missing,"chosen_artifact":chosen,
            "source_only_not_kernel_acceptance":True}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source-zip",type=Path,required=True)
    p.add_argument("--inventory",type=Path,required=True)
    p.add_argument("--archives",type=Path,required=True)
    p.add_argument("--report",type=Path,required=True)
    p.add_argument("--report-only",action="store_true")
    a=p.parse_args();inv=json.loads(a.inventory.read_text())
    need(filehash(a.source_zip)==inv["source_preflight"]["sha256"],"source-preflight ZIP hash mismatch")
    with zipfile.ZipFile(a.source_zip) as z:source=json_read(z,"source_receipt.json")
    r=plan(source,inv,a.archives)
    a.report.write_text(json.dumps(r,indent=2)+"\n")
    print(json.dumps({k:v for k,v in r.items() if k not in ("missing_modules","chosen_artifact","absent_artifacts")},indent=2))
    return 0 if r["status"]=="READY_FOR_ENDPOINT_REPLAY" or a.report_only else 2
if __name__=="__main__":raise SystemExit(main())
