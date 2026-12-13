#!/usr/bin/env python3
"""Rebuild compact components without overwriting any original Lean file."""
from pathlib import Path
import hashlib
import re
import shutil
import subprocess
import sys
import tempfile
from unitfiles import emit
from tiles import split

SDIR = Path("Friedland/Workstreams/SQUARE-H2/2026-12-13")
GEN = Path("scripts/friedland_compact_body.py")
STAGES = [("SC",32,33),("Pairs",34,67),("Ranks",68,94),
          ("Triples",95,130),("Sched",131,140),("Sat",141,164),("Cards",166,170)]
def run(tmp, *args):
    subprocess.run([sys.executable,*args],cwd=tmp,check=True,stdout=subprocess.DEVNULL)

def bodies(out):
    run(Path.cwd(), GEN,"square-coverage",out/"SquareNew.lean")
    base=(out/"SquareNew.lean").read_text()
    with tempfile.TemporaryDirectory() as folder:
        tmp=Path(folder)
        for src in [SDIR, Path("ResearchVerification/Friedland")]:
            shutil.copytree(src,tmp/src)
        (tmp/GEN.parent).mkdir(exist_ok=True)
        shutil.copyfile(GEN,tmp/GEN)
        run(tmp,SDIR/"exact-assembly/stage.py")
        run(tmp,GEN,"square-endpoint","All.lean")
        src=(tmp/"All.lean").read_text()
        package = tmp/"ResearchVerification/Friedland/SquareH2"
        emit(out,[(package/f"SimplifiedSubmission{m}.lean").read_text()
                  for m in ["SparseReplay1009","SparseJetUnits","AllJetUnits"]])
    ms=list(re.finditer(r'^-- (ResearchVerification\..*)$',src,re.M))
    if len(ms)!=171:
        raise ValueError("Recompute module ordering")
    prev="SquareNew"
    for mod,x,y in STAGES:
        chunks=["import "+prev+"\n"]
        for i in range(x,y+1):
            if "-- "+ms[i][1]+"\n" in base:
                raise ValueError(ms[i][1])
            chunks.append(src[ms[i].start():ms[i+1].start() if i+1<len(ms) else None])
        (out/(mod+".lean")).write_text("".join(chunks))
        prev=mod
    split(out)
    for src in [SDIR/"diagonal-stack",SDIR/"even-and-geometry"]:
        for p in src.glob("*.lean"):
            shutil.copyfile(p,out/p.name)

def hashes(out):
    return {p.name:hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(out.glob("*.lean"))}

if __name__=="__main__":
    out=Path(sys.argv[1]).resolve()
    out.mkdir(exist_ok=False)
    bodies(out)
    for name,digest in hashes(out).items():
        print(digest,name)
