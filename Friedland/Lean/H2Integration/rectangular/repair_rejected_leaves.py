#!/usr/bin/env python3
"""Repair only six rejected rectangular submission leaves from run 49298080618.
Keep the accepted 20 files byte-identical and authenticate every original input.
No proof obligation or OMA.solution statement is changed.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

BASE = Path(__file__).resolve().parents[1]
PREFIX = "proofs/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H2.R2."
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MANIFEST_BLOB = "4a370d104ed7be5acc199dc300e1f9c2bb4a265a"
ROUTE_HASH = "4f35dc017f41bac0c5c1aae2bdd8f6f6a6634a0a8d29f20d0889ed15626d7cb0"
# Every line number refers to the exact authenticated draft, before any edits.
# All deleted lines belong to unused local variable/instance declarations.
PATCHES = {
    "H2.R1.H1.R1.H3": ("bd10fb007de183ddbe57229f079644cd4d0b21df8ec59513e4ee73ec5d841d6b", [(6400,6401)]),
    "H3.R1.H1.R1.H3": ("1ef61d7440d1f774f3bb5d6e1a084c1981dd7df0fa0ea118d66e8a5543cc759f", [(6400,6401)]),
    "H3.R1.H2.R1.H2": ("0dc5eaf8a9ef17de2f3c30e5397a6cd6d039af7423749048cf919d0f254dca16", [(6628,6629)]),
    "H3.R1.H2.R1.H3": ("9056ba0bccffd80368240f23ae026206f2b35dc58694824308b7dd098751d527", [(6628,6629)]),
    "H2.R1.H2.R1.H3.R1.H1": ("378310fc741238a503af0ecfc7d0590232e9d2307496396fe0a851d632f14900", [(6166,6167),(6202,6207)]),
    "H2.R1.H2.R1.H3.R1.H2": ("16eac01f8b4b64c803c9bc2545e3e5f89854682b149115904b6cef0ac76632e8", [(9442,9445),(9461,9465),(10398,10402),(10414,10417),(10527,10532)]),
}
def require(ok, message):
    if not ok: raise RuntimeError(message)
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()
def key(d): return sha(json.dumps(d,sort_keys=True,separators=(",",":")).encode())
def read(p): return json.loads(p.read_bytes())
def save(p,d):
    t=p.with_suffix(".tmp");t.write_text(json.dumps(d,indent=2)+"\n");t.replace(p)
def repair(name, raw):
    digest, ranges = PATCHES[name]
    require(sha(raw)==digest, "changed failed source "+name)
    lines=raw.decode().splitlines(keepends=True)
    omit={i for lo,hi in ranges for i in range(lo,hi+1)}
    deleted="".join(lines[i-1] for i in sorted(omit))
    require(not re.search(r"(?m)^(?:theorem|lemma|def|abbrev|namespace|end)\b",deleted),
            "attempted to remove a mathematical declaration or scope")
    # The orphan chartCase instance is never used: its target definition was
    # excluded by the original slice. Do not remove a live instance.
    if "chartCase" in deleted:
        require(raw.decode().count("chartCase")==2,"chartCase used elsewhere")
    if name=="H2.R1.H2.R1.H3.R1.H2":
        require(lines[8482].strip()=="apply hd.map_nhds_eq_of_surj","changed spectral proof")
        # No extra assumption: finite dimensional complex normed spaces are complete.
        # The fallback is for older mathlib spelling; both alternatives are kernel checked.
        lines[8482]="  letI : CompleteSpace (Space B) := by\n    first | exact FiniteDimensional.completeSpace ℂ (Space B) | exact FiniteDimensional.complete ℂ (Space B)\n"+lines[8482]
    patched="".join(s for i,s in enumerate(lines,1) if i not in omit).encode()
    require(len(patched)<=512*1024, "size cap")
    for marker in ("theorem OMA.solution",):
        require(raw.decode().split(marker)[-1]==patched.decode().split(marker)[-1],
                "endpoint changed")
    require(not re.search(rb"\b(sorry|admit|native_decide|unsafe|axiom)\b",patched),
            "untrusted declaration")
    return patched
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ("fc","old","inputs","out"): ap.add_argument(n,type=Path)
    ap.add_argument("--prepare-only",action="store_true")
    a=ap.parse_args()
    fc,old,inputs,out=map(Path.resolve,(a.fc,a.old,a.inputs,a.out))
    manifest=(BASE/"partial/evidence/manifest.json").read_bytes()
    require(blob(manifest)==MANIFEST_BLOB,"manifest changed")
    m=json.loads(manifest)
    require(subprocess.check_output(["git","-C",str(fc),"rev-parse","HEAD"],text=True).strip()==FC,
            "wrong formal-conjectures pin")
    for n in ("lean-toolchain","lake-manifest.json"):
        require((fc/n).read_bytes()==subprocess.check_output(["git","-C",str(fc),"show","HEAD:"+n]),"changed FC pin "+n)
    env=dict(os.environ,OMA_FC=str(fc),OMA_LINT_MERGED="1",LEAN_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1")
    for n in ("OMA_FC_TEMPLATE","OMA_FC_SHARED_SOURCES","LEAN_PATH"):env.pop(n,None)
    version=subprocess.check_output(["lean","--version"],cwd=fc,env=env,text=True).strip()
    require("version 4.33.1," in version,"wrong Lean")
    route_path=old/"drafts/route.json"
    require(sha(route_path.read_bytes())==ROUTE_HASH,"route changed")
    route=read(route_path); files=route["files"]
    require(len(files)==26 and route["upstream"]==m["upstream"],"wrong route")
    ext={n:sha((fc/n).read_bytes()) for n in ("lean-toolchain","lake-manifest.json")}
    old_receipts={}
    for p in (old/"receipts").glob("*.json"):
        r=read(p);v=r["result"];name=r["file"]
        require(name in files and name not in old_receipts,"invalid or duplicate receipt")
        sig=key(dict(official=m["official_inputs"],pin=m["upstream"],chain=files[name]["chain"],
                     lean=version,manifest=ext,mode="tools/check.sh full"))
        require(r["key"]==sig and p.stem==sig and r["hash"]==key(v) and v["file"]==name,"receipt binding mismatch")
        old_receipts[name]=r
    require(set(old_receipts)==set(files),"missing receipts")
    accepted={n for n,r in old_receipts.items() if r["status"]==0 and r["result"].get("verdict")=="accepted"
              and r["result"].get("ok") is True and not r["result"].get("errors")}
    fail={PREFIX+n+".lean" for n in PATCHES}
    require(len(accepted)==20 and set(files)-accepted==fail,"unexpected rejection set")
    require(not out.exists(),"fresh output required")
    out.mkdir(parents=True); stage=out/"stage";stage.mkdir(); receipts=out/"receipts";receipts.mkdir()
    for n,h in m["official_inputs"].items():
        b=(inputs/n).read_bytes();require(blob(b)==h,"changed upstream input "+n)
        q=stage/n;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
    report={"source_run":49298080618,"source_artifact":16760596294,"upstream":m["upstream"],
            "fc":FC,"lean":version,"reused":sorted(accepted),"patched":{},"results":{}}
    for n,info in files.items():
        raw=(old/"drafts"/n).read_bytes()
        require(sha(raw)==info["sha256"] and len(raw)==info["bytes"],"draft hash "+n)
        if n in fail:
            k=n[len(PREFIX):-5]; raw=repair(k,raw)
            report["patched"][n]={"old_sha256":info["sha256"],"sha256":sha(raw),"blob":blob(raw),"bytes":len(raw)}
        dest=stage/n;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
    # Only failed proof leaves change. All 20 accepted nodes and their ancestry are unchanged.
    for n in accepted:
        p=files[n]["parent"]
        require(p is None or p in accepted,"accepted node with unaccepted ancestor")
        r=old_receipts[n];save(receipts/(r["key"]+".json"),r)
    save(out/"summary.json",report)
    print("Authenticated 20 accepted files; repaired 6 rejected leaves.",flush=True)
    if a.prepare_only:return 0
    for i,n in enumerate(files):
        if n not in fail:continue
        verdict=out/f"verdict-{i}.json";log=out/f"checker-{i}.log"
        start=time.monotonic()
        with log.open("w") as f:
            proc=subprocess.run(["bash","tools/check.sh",n,str(verdict)],cwd=stage,env=env,stdout=f,stderr=subprocess.STDOUT)
        try:v=read(verdict)
        except (OSError,ValueError):v={}
        ok=(proc.returncode==0 and v.get("file")==n and v.get("verdict")=="accepted"
            and v.get("ok") is True and not v.get("errors"))
        report["results"][n]={"accepted":ok,"returncode":proc.returncode,"verdict":v,
                              "wall_seconds":round(time.monotonic()-start,3),"log_sha256":sha(log.read_bytes())}
        save(out/"summary.json",report)
        print(json.dumps({"file":n,"accepted":ok,"reason":v.get("reason"),"log":v.get("log","")[-10000:]},ensure_ascii=False),flush=True)
    count=sum(x["accepted"] for x in report["results"].values())
    print("Accepted",20+count,"of 26",flush=True)
    return 0 if count==6 else 1
if __name__=="__main__":raise SystemExit(main())
