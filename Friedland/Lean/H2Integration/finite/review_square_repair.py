#!/usr/bin/env python3
"""One-shot repair of the research review endpoint; never an upstream submission.

Reuse the exact already checked closure from run 49939793405. The only fresh
Lean source is ReviewSquare, with a collision-free declaration identifier.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import zipfile

PREVIOUS_ZIP = "e9b25f6f749a6e0ebbd96a94526f324637dec8d6ef3e9bbeb35b5d278b507e7f"
SOURCE_ZIP = "36d71a34313d3d8b994bbb860dfdaf56abe060456501278f602b82ceda3e81cc"
OLD_REVIEW = "0b3cc8217b3b4574f2879272d92c124ab827620e0300ea8d3592a82a209b0fb8"
ASSEMBLY = "0c441cf931ef46c5b230b1e7f4c9f25c080ee94c1ed8fb66c4bbb6d00b463ddd"
ASSEMBLY_OBJ = "d51456633c6698f63d039a63b9cdc7f406799051b542d0b6c2d788052c75913a"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
NEW_NAME = b"ResearchVerification.Friedland.SquareH2.Review.solution"
TARGET = b"OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2"
FLAGS = ["-j1", "-DElab.async=false", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def digest_bytes(raw):
    return hashlib.sha256(raw).hexdigest()

def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def read_json(p):
    return json.loads(p.read_bytes())

def patch(raw):
    need(digest_bytes(raw) == OLD_REVIEW, "old ReviewSquare source mismatch")
    need(raw.count(b"OMA.solution") == 3, "unexpected identifier count")
    expected = (b"import SquareAssembly\n\ntheorem OMA.solution :\n    " + TARGET
        + b" :=\n  ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.square_h2\n"
        + b"\n#oma_guard proof OMA.solution " + TARGET
        + b"\n#print axioms OMA.solution\n")
    need(raw == expected, "unexpected review source shape")
    return raw.replace(b"OMA.solution", NEW_NAME)

def prior(path):
    need(sha(path) == PREVIOUS_ZIP, "prior artifact digest mismatch")
    with zipfile.ZipFile(path) as z:
        need(len(z.namelist()) == len(set(z.namelist())), "duplicate prior ZIP members")
        r = json.loads(z.read("endpoint/full_receipt.json"))
        delta = json.loads(z.read("endpoint/receipt.json"))
        chosen = json.loads(z.read("selected_olean_hashes.json"))
        review = z.read("endpoint/failed/project/ReviewSquare.lean")
        failure = z.read("endpoint/failed/project/ReviewSquare.log")
        need(r["fc"] == FC and r["flags"] == FLAGS and r["memory_cap_gib"] == 9,
             "wrong toolchain or flags")
        need(r["source_ready"] and r["case_kernel_accepted"] and
             not r["endpoint_kernel_accepted"], "unexpected prior state")
        need(len(r["cases"]) == 61 and all(v["kernel_accepted"] for v in r["cases"].values()),
             "incomplete case receipts")
        need(set(r["checked"]) == {"SquareAssembly"} and
             set(r["failures"]) == {"ReviewSquare"} and not r["blocked"],
             "unexpected prior endpoint state")
        need(len(chosen) == len(r["reused"]) == 15030 and
             chosen == {n:v["olean"] for n,v in r["reused"].items()}, "prior selection mismatch")
        need(set(r["closure"]) == set(chosen) | {"SquareAssembly","ReviewSquare"},
             "wrong complete closure")
        f = r["failures"]["ReviewSquare"]
        need(f["source"] == OLD_REVIEW and f["dependencies"] == {"SquareAssembly":ASSEMBLY_OBJ}
             and f["lean"]["returncode"] != 0 and digest_bytes(failure) == f["lean"]["sha256"],
             "unbound prior review failure")
        need(b'`OMA.solution` has already been declared' in failure and
             b"OMA.solution does not have the catalogued statement's type" in failure,
             "unexpected review failure")
        a = r["checked"]["SquareAssembly"]
        need(delta["checked"] == r["checked"] and not delta["reused"],
             "prior delta mismatch")
        need(a["source"] == ASSEMBLY and a["olean"] == ASSEMBLY_OBJ,
             "assembly pin mismatch")
        need(all(a[k]["returncode"] == 0 for k in ("lean","audit","kernel")),
             "assembly did not pass")
        files = {}
        for suffix, h in ((".lean",a["source"]),(".olean",a["olean"]),
                          (".log",a["lean"]["sha256"]),(".kernel",a["kernel"]["sha256"]),
                          (".audit",a["audit"]["sha256"])):
            raw = z.read("endpoint/project/SquareAssembly"+suffix)
            need(digest_bytes(raw) == h, "assembly artifact mismatch "+suffix)
            files[suffix] = raw
        # Check the exact entire original dependency DAG again, including assembly.
        accepted = {}
        rows = dict(r["reused"], SquareAssembly=a)
        for n, source in r["closure"].items():
            if n == "ReviewSquare":
                continue
            v = rows[n]
            need(re.fullmatch(r"[A-Za-z0-9_]+",n) is not None, "invalid module name")
            need(v["source"] == source and v["lean"]["returncode"] == v["kernel"]["returncode"] == 0,
                 "unverified original module "+n)
            need(all(accepted.get(d) == h for d,h in v["dependencies"].items()),
                 "prior dependency mismatch "+n)
            accepted[n] = v["olean"]
        need(accepted == dict(chosen,SquareAssembly=ASSEMBLY_OBJ), "prior DAG mismatch")
    return r, chosen, files, patch(review)

def phase(command, cwd, env, log, *, capped=False):
    cap = ["sudo","-n","systemd-run","--quiet","--scope","-p","MemoryMax=9G",
           "-p","MemorySwapMax=0","-p","OOMPolicy=kill",
           "--uid="+str(os.getuid()),"--gid="+str(os.getgid()),"--"]
    carry = ["/usr/bin/env"]+[k+"="+env[k] for k in
        ("PATH","HOME","ELAN_HOME","LEAN_PATH","LEAN_NUM_THREADS","OPENBLAS_NUM_THREADS",
         "OMP_NUM_THREADS","MKL_NUM_THREADS","LD_LIBRARY_PATH") if k in env]
    stats = log.with_suffix(log.suffix+".resources")
    cmd = (cap+carry+["/usr/bin/time","-v","-o",str(stats)]+command) if capped else command
    start = time.monotonic()
    with log.open("wb") as f:
        p = subprocess.run(["timeout","--kill-after=30s",str(1800 if capped else 120),*cmd],
                           cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT)
    row = dict(returncode=p.returncode,seconds=round(time.monotonic()-start,3),sha256=sha(log))
    if stats.is_file():
        m = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)",stats.read_text())
        if m: row["maxrss_kib"] = int(m.group(1))
        row["resources_sha256"] = sha(stats)
    return row

def main():
    need(__debug__, "do not run with -O")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--previous",type=Path,required=True)
    p.add_argument("--source-zip",type=Path)
    p.add_argument("--stage",type=Path)
    p.add_argument("--fc",type=Path)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--preflight-only",action="store_true")
    a = p.parse_args()
    report, chosen, files, review = prior(a.previous)
    out=a.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    receipt = dict(scope="research endpoint only; not official submission or merge",
                   prior_artifact_sha256=PREVIOUS_ZIP,prior_cases=61,
                   prior_exact_dag_modules=15031,old_review_sha256=OLD_REVIEW,
                   new_review_sha256=digest_bytes(review),fresh_kernel_accepted=False)
    def save():
        (out/"repair_receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    (out/"ReviewSquare.lean").write_bytes(review)
    save()
    if a.preflight_only:
        print("Prior artifact and all 15031 dependency records authenticated; review source patched. NO NEW LEAN CHECK.")
        return
    need(a.source_zip is not None and a.stage is not None and a.fc is not None,"missing replay inputs")
    need(sha(a.source_zip) == SOURCE_ZIP,"wrong source preflight")
    with zipfile.ZipFile(a.source_zip) as z:
        source=json.loads(z.read("source_receipt.json"))
    need(source["closure"]==report["closure"] and source["case_modules"]==report["case_modules"],
         "changed original source closure")
    stage=a.stage.resolve(); fc=a.fc.resolve()
    st=read_json(stage/"stage_receipt.json")
    need(st["status"]=="STAGED_PREREQUISITES" and st["selected_modules"]==15030 and
         st["remaining_modules"]==2 and st["greedy_selection_matches"] and
         not st["compile_performed"] and len(st["reuse_shard"])==6,"incomplete fresh stage")
    need(read_json(stage/"selected_olean_hashes.json")==chosen,"stage differs from original replay")
    folders=[stage/"closure/project",stage/"closure/numbers"]
    folders += [Path(d)/"work" for d in st["reuse_shard"]]
    need(all(d.is_dir() and d.resolve().is_relative_to(stage) for d in folders),"bad stage folders")
    # One flat view; a duplicate numeric helper is accepted only if it is the
    # exact selected object. Hard links avoid another multigigabyte copy.
    flat=stage/"review-repair-flat"
    flat.mkdir(exist_ok=False)
    for n,h in chosen.items():
        row=report["reused"][n]
        valid=[]
        for d in folders:
            obj=d/(n+".olean"); src=d/(n+".lean")
            if obj.is_file() and src.is_file() and sha(obj)==h and sha(src)==row["source"]:
                valid.append(d)
        need(valid,"no exact staged object for "+n)
        for suffix in (".olean",".lean"):
            os.link(valid[0]/(n+suffix),flat/(n+suffix))
    for suffix,raw in files.items():
        (flat/("SquareAssembly"+suffix)).write_bytes(raw)
    need(len(list(flat.glob("*.olean")))==15031,"unexpected number of staged objects")
    receipt["reused_olean_count"]=15031
    save()
    need(subprocess.check_output(["git","-C",str(fc),"rev-parse","HEAD"],text=True).strip()==FC,
         "wrong formal-conjectures commit")
    for n in ("lean-toolchain","lake-manifest.json"):
        need((fc/n).read_bytes()==subprocess.check_output(["git","-C",str(fc),"show","HEAD:"+n]),
             "changed "+n)
    env=dict(os.environ,LEAN_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1",
             OMP_NUM_THREADS="1",MKL_NUM_THREADS="1")
    external=[str((fc/x).resolve()) for x in env.get("LEAN_PATH","").split(os.pathsep) if x]
    need(external,"invoke with lake env")
    env["LEAN_PATH"]=os.pathsep.join([str(out),str(flat),*external])
    version=subprocess.check_output(["lean","--version"],cwd=fc,env=env,text=True).strip()
    need(version==report["lean"],"Lean version differs from prior replay")
    receipt["lean_version"]=version
    receipt["flags"]=FLAGS
    receipt["memory_cap_gib"]=9
    receipt["compile"]=phase(["lean",*FLAGS,"-o","ReviewSquare.olean","ReviewSquare.lean"],
                             out,env,out/"ReviewSquare.log",capped=True)
    save()
    need(receipt["compile"]["returncode"]==0,"review compilation failed")
    need((out/"ReviewSquare.log").read_text().count("OMA guard: ok")==1,"missing exact statement guard")
    audit=Path(__file__).resolve().parent.parent/"audit.py"
    need(hashlib.sha1(b"blob "+str(audit.stat().st_size).encode()+b"\0"+audit.read_bytes()).hexdigest()
         =="f02de86008c3ccc0d68c750a2c5ddbeeebc7371d","changed axiom audit")
    receipt["audit"]=phase([sys.executable,"-B",str(audit),"ReviewSquare.lean","ReviewSquare.log"],
                          out,env,out/"ReviewSquare.audit")
    save()
    need(receipt["audit"]["returncode"]==0,"review axiom audit failed")
    receipt["kernel"]=phase(["leanchecker","ReviewSquare"],out,env,out/"ReviewSquare.kernel",capped=True)
    save()
    need(receipt["kernel"]["returncode"]==0,"review kernel failed")
    need(sha(out/"ReviewSquare.lean")==receipt["new_review_sha256"],"changed review source")
    receipt["new_review_olean_sha256"]=sha(out/"ReviewSquare.olean")
    receipt["fresh_kernel_accepted"]=True
    save()
    print("RESEARCH REVIEW ACCEPTED: exact original target, guard, axiom audit and kernel; 15031 reused, 1 freshly checked. NOT official submission.")

if __name__=="__main__":
    main()
