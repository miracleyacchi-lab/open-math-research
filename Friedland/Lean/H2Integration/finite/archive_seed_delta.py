#!/usr/bin/env python3
"""Keep new verified seed-closure objects and diagnostics, not copies of prior archives.

The full run receipt is preserved as full_receipt.json. receipt.json is a
reusable *partial* closure, containing only freshly verified modules. All
referenced source, object and check-log hashes are verified before copying.
The caller must also provide the original shared and numerical archives on
the next invocation. A delta is never a proof of its omitted dependencies.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil

def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def require(ok, why):
    if not ok:
        raise RuntimeError(why)

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("source",type=Path)
    a.add_argument("out",type=Path)
    a.add_argument("--log",type=Path)
    a=a.parse_args()
    a.out.mkdir(parents=True,exist_ok=False)
    if a.log and a.log.is_file():
        shutil.copyfile(a.log,a.out/"run.log")
    src=a.source/"receipt.json"
    if not src.is_file():
        print("No recovery receipt was produced; diagnostics only.")
        return
    r=json.loads(src.read_bytes())
    shutil.copyfile(src,a.out/"full_receipt.json")
    checked=r.get("checked",{})
    reused=r.get("reused",{})
    failures=r.get("failures",{})
    require(not set(checked)&set(reused) and not (set(checked)|set(reused))&set(failures),
            "contradictory receipt")
    require(not checked or r.get("source_ready") is True, "checked modules without source closure")
    def folder(n):
        require(n.isidentifier(), "invalid module name "+n)
        found=[a.source/d for d in ("project","numbers") if (a.source/d/(n+".lean")).is_file()]
        require(len(found)==1,"missing or ambiguous module "+n)
        return found[0]
    def copy(p, target, expected=None):
        require(p.is_file() and not p.is_symlink(),"missing or symlinked evidence "+str(p))
        if expected is not None:
            require(digest(p)==expected,"evidence hash mismatch "+str(p))
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(p,target)
        if expected is not None:
            require(digest(target)==expected,"copied evidence mismatch "+str(target))
    for n,v in checked.items():
        f=folder(n)
        require(r["closure"].get(n)==v["source"],"unbound source "+n)
        require(v["lean"]["returncode"]==v["kernel"]["returncode"]==0,"failed check "+n)
        require("audit" not in v or v["audit"]["returncode"]==0,"failed audit "+n)
        expected={".lean":v["source"],".olean":v["olean"],
                  ".log":v["lean"]["sha256"],".kernel":v["kernel"]["sha256"]}
        if "audit" in v: expected[".audit"]=v["audit"]["sha256"]
        for suffix,h in expected.items():
            copy(f/(n+suffix),a.out/f.name/(n+suffix),h)
        ok=f/(n+".ok")
        if ok.is_file():
            required="".join(expected[ext]+"  "+n+ext+"\n" for ext in (".lean",".olean",".log"))
            require(ok.read_text()==required,"invalid numerical marker "+n)
            copy(ok,a.out/f.name/ok.name,digest(ok))
    for n,v in failures.items():
        f=folder(n)
        for ext in (".lean",".log",".kernel",".audit"):
            p=f/(n+ext)
            if p.is_file():
                copy(p,a.out/"failed"/f.name/p.name)
    delta=dict(r,archive_mode="delta; original archives still required",reused={})
    (a.out/"receipt.json").write_text(json.dumps(delta,indent=2)+"\n")
    print("Retained",len(checked),"freshly checked modules;",len(reused),
          "reused modules refer to their original archives;",len(failures),"failures.")

if __name__=="__main__":
    main()
