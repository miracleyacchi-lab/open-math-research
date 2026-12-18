#!/usr/bin/env python3
"""Export proof arrays for a chosen pilot seat from the actual row builder."""
import argparse
from pathlib import Path
import json
from paired_mod_export157 import test

a=argparse.ArgumentParser()
a.add_argument("receipt")
a.add_argument("--seed",type=int,default=1)
a.add_argument("--receiver",type=int,default=0)
a.add_argument("--seat",type=int,default=0)
args=a.parse_args()
r=json.loads(Path(args.receipt).read_text())
proof={}
d=test(r,args.seed,proof,(args.receiver,args.seat))
assert d is not None and proof
proof["format"]=[r["a"],r["b"],r["c"],r["rank"]]
proof["seed"]=args.seed
print(json.dumps(proof,separators=(",",":")))
