#!/usr/bin/env python3
"""Replay the seven plain NEAR12 residual packets and emit typed Lean data.
Requires a pinned local checkout (does not fetch or modify Git)."""
import argparse
from pathlib import Path
import hashlib
import json
import subprocess

CASES = [(19,65,5),(21,71,5),(21,73,5),(21,75,5),(24,74,5),(24,75,5),(24,76,5)]
P = "Friedland/Workstreams/RECT-H3/2026-12-16/twelve-sixtyfive-and-seam-atlas"
PIN = "1660eff1a996e3ec08a68beabc19a621409667b0"
ap=argparse.ArgumentParser()
ap.add_argument("repo",type=Path)
ap.add_argument("--target", choices=["json","table"],default="json")
ap.add_argument("--axis",type=int,default=19)
ap.add_argument("--width",type=int,default=65)
args=ap.parse_args()
script=subprocess.check_output(["git","-C",str(args.repo),"show",f"{PIN}:{P}/near12.py"])
evidence=subprocess.check_output(["git","-C",str(args.repo),"show",f"{PIN}:{P}/near12.log"])
archive=[json.loads(line) for line in evidence.splitlines() if line.strip()]
assert [(p["a"],b,t) for p in archive for b,t in p["fail"] if t<=15]==CASES
NS={};exec(compile(script, "near12.py", "exec"),NS)
for a,b,t in CASES:
    if args.target=="table" and (a,b)!=(args.axis,args.width):continue
    c=a+b-2+t
    graph=NS["graph"](a,b,t)
    M,K,d,e,X=graph
    for variant in range(16):
        edges=NS["fill"](a,b,t,variant,graph)
        if edges is not None:break
    if edges is None:raise RuntimeError("pinned replay unexpectedly failed")
    NS["verify"](a,b,t,graph,edges)
    rows=[]
    for i,m in enumerate(M):
        row=[(g,p-1) for h,g,p,extra in edges if h==i]
        assert all(not extra for _,_,_,extra in edges)
        remainder=m-sum(p+1 for _,p in row)
        assert remainder>=0
        row.extend([(None,0)]*remainder)
        rows.append(row)
    assert all(sum(p+1 for _,p in row)==m for row,m in zip(rows,M))
    H=max(d)+1
    bounds=[]
    for g in range(a):
        act=[(h,p+1) for h,row in enumerate(rows) for dest,p in row if dest==g]
        assert all(h!=g and (h+1)%a!=g and d[h]+1<=p<=e[g] for h,p in act)
        ticket=sum((d[h]+1)*p for h,p in act)
        deriv=sum(d[h]*p for h,p in act)
        bounds.append((e[g]*K[g] - ticket - e[g]*H, deriv-X[g]))
    assert min(x for x,_ in bounds)>=0 and min(y for _,y in bounds)>=0
    if args.target=="table":
        print(",\n".join("  #["+", ".join(f'(some {g},{p})' if g is not None else '(none,0)'
            for g,p in row)+"]" for row in rows))
    else:
        print(json.dumps(dict(a=a,b=b,c=c,r=sum(M),variant=variant,packet_count=len(edges),
            three_way_margin=min(x for x,_ in bounds),derivative_surplus=min(y for _,y in bounds),
            source_sha256=hashlib.sha256(script).hexdigest(),row_hash=hashlib.sha256(str(rows).encode()).hexdigest())))
