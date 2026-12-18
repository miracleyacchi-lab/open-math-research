#!/usr/bin/env python3
"""Audit exact catalog order and report counts without regenerating matrices."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json
import sys
from paired_roster_catalog155 import read_pin
from paired_mod_catalog155 import p

_, cases, _ = read_pin(sys.argv[1])
data=Path(sys.argv[2]).read_bytes()
result=[json.loads(line) for line in data.splitlines()]
expected=[(a,b,a+b-2+t) for a,b,t in cases]
assert len(result)==102
assert [(r["a"],r["b"],r["c"]) for r in result]==expected
assert all(r["prime"]==p and r["seat_matrices"]>0 and "status" not in r for r in result)
print("Exact matching residual formats:",len(result))
print("Primes:",sorted({r["prime"] for r in result}))
print("Seed frequencies:",dict(sorted(Counter(r["seed"] for r in result).items())))
print("Actual projected full-rank seat matrices:",sum(r["seat_matrices"] for r in result))
print("Actual kernel charts:",sum(r["kernel_charts"] for r in result))
print("Required kernel pivots:",sum(r["pivots"] for r in result))
print("Replay JSONL SHA256:",sha256(data).hexdigest())
