#!/usr/bin/env python3
from paired_roster_catalog155 import read_pin, receipts
from paired_mod_catalog155 import test, p
from hashlib import sha256
from pathlib import Path
import argparse
import json

def canonical(obj):
    return json.dumps(obj,separators=(",",":"),ensure_ascii=True)

def run(repo, max_seeds):
    script, cases, ns = read_pin(repo)
    for a,b,t in cases:
        r=receipts(script,a,b,t,ns)
        for seed in range(1,max_seeds+1):
            h=test(r,seed)
            if h is None:
                continue
            seats=h["seat_matrices"]
            out=dict(a=a,b=b,c=r["c"],rank=r["rank"],prime=p,seed=seed,
                geometry_sha256=sha256(canonical(r).encode()).hexdigest(),
                middle_sha256=h["actual_middle_sha256"],
                proof_sha256=sha256(canonical(h).encode()).hexdigest(),
                seat_matrices=len(seats),seat_rank_sum=sum(s["rank"] for s in seats),
                kernel_charts=len(h["kernel_charts"]),pivots=h["required_kernel_pivot_checks"])
            print(canonical(out),flush=True)
            break
        else:
            print(canonical(dict(a=a,b=b,c=r["c"],rank=r["rank"],status="no seed passed")),flush=True)

if __name__ == "__main__":
    a=argparse.ArgumentParser()
    a.add_argument("repo")
    a.add_argument("--seeds",type=int,default=4)
    args=a.parse_args()
    run(args.repo,args.seeds)
