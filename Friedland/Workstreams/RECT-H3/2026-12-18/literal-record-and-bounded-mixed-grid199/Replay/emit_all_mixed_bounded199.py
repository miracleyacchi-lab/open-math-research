#!/usr/bin/env python3
"""Draft all mixed seats and grids from the fixed exact matrices.

Runs no Lean. The JSON plan has rank dependencies in compilation order
inside each format and preserves the origin of every numerical chart.
"""
import argparse,json,re,shutil,subprocess,sys
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument("src",type=Path)
p.add_argument("out",type=Path)
a=p.parse_args()
s,d=a.src.resolve(),a.out.resolve()
assert s!=d and s not in d.parents
d.mkdir(parents=True,exist_ok=False)
data=json.loads((s/"overlap-packed196.json").read_text())
assert len(data)==28 and len({(tuple(x["format"]),x["receiver"],x["seat"]) for x in data})==28
parts="Receiver Succ1 Donor1 Tail1 Succ2 Donor2 Tail2".split()
records={}
def split(script,folder,stem,*args):
    return subprocess.check_output([sys.executable,str(s/script),str(folder),stem,*args],text=True).split()
def copy_from(src,folder):
    assert src.is_file(),str(src)
    dst=folder/src.name
    if dst.is_file():
        assert src.read_bytes()==dst.read_bytes()
    else:
        shutil.copyfile(src,dst)
for row in sorted(data,key=lambda v:(v["format"],v["receiver"],v["seat"])):
    a,b,c,_=row["format"]; r,t=row["receiver"],row["seat"]
    fmt=f"A{a}B{b}C{c}"; short=f"{fmt}R{r}S{t}"; stem="PairedBind"+short
    old=s/"exceptional-third"/fmt
    folder=d/fmt; folder.mkdir(exist_ok=True)
    info=records.setdefault(fmt,{"format":row["format"],"seats":[]})
    charts=[]
    for chart in dict.fromkeys(row["checked_chart_modules"]):
        blocks=sorted((s/"overlap-packed196").glob(chart+"Block*.lean"),
                      key=lambda x:int(x.stem.rsplit("Block",1)[1]))
        assert blocks
        for f in [s/"overlap-packed196"/(chart+"Data.lean"),*blocks,
                  s/"overlap-packed196"/(chart+".lean")]:
            copy_from(f,folder)
            charts.append(f.stem)
    copy_from(old/(stem+"Rank.lean"),folder)
    copy_from((s/"overlap-numeric")/("OverlapNumeric"+short+".lean"),folder)
    copy_from(old/("PairedConcrete"+short+".lean"),folder)
    bindings=[]
    for j,part in enumerate(parts):
        name=stem+part
        src=(old/(name+".lean")).read_text()
        assert f"import {row['checked_chart_modules'][j]}\n" in src
        src=re.sub(r"matrixOf (OverlapChart\w+)\.(pivot|rest)\b",r"\1.\2.matrix",src)
        (folder/(name+".lean")).write_text(src)
        bindings+=split("split_overlap_literal198.py",folder,name)
    final=split("split_overlap_final198.py",folder,stem,"--width",str(len(row["columns"])))
    info["seats"].append({"receiver":r,"seat":t,"width":len(row["columns"]),
       "packed":charts,"literal":bindings,"final":["OverlapNumeric"+short,*final]})
for fmt,info in records.items():
    old=s/"exceptional-third"/fmt
    folder=d/fmt
    name="PairedExactOverlapGrid"+fmt
    before=(old/(name+"195.lean")).read_text()
    refs=re.findall(r"(?m)^import (PairedBind\w+Rank)$",before)
    expected={f"PairedBind{fmt}R{v['receiver']}S{v['seat']}Rank" for v in info["seats"]}
    assert set(refs)==expected
    after=re.sub(r"(?m)^import (PairedBind\w+Rank)$",r"import \g<1>198",before)
    (folder/(name+"199.lean")).write_text(after)
    info["grid"]=name+"199"
    info["external_imports"]=sorted({m for p in folder.glob("*.lean")
        for m in re.findall(r"(?m)^import (\S+)$",p.read_text())
        if not (folder/(m+".lean")).exists()})
for folder in d.iterdir():
    for path in folder.glob("*.lean"):
        assert all(ord(c)>=32 or c in '\n\t' for c in path.read_text()),str(path)
(d/"PLAN.json").write_text(json.dumps(records,indent=2)+"\n")
print({f:len(x["seats"]) for f,x in records.items()})
