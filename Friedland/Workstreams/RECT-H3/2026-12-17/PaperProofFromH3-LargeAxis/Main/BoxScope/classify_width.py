#!/usr/bin/env python3
"""Instrument the frozen exact classifier without patching it.

Check source and official replay hashes, enumerate terminal analytic
subboxes independently, check every split covers its parent, and
fingerprint the leaf cover. This is not a tensor-rank experiment.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import importlib.util
import json
import sys
import time
assert __debug__, "Run without -O"
sys.dont_write_bytecode = True
D = Path(__file__).resolve().parent
frozen = D / "frozen"
src = frozen / "fortyeight.py"
hashes = {}
for line in (frozen / "SHA256SUMS").read_text().splitlines():
    digest, name = line.split(maxsplit=1)
    hashes[name.lstrip("*")] = digest
for name in ("fortyeight.py", "fortyeight.log", "FORTYEIGHT.md", "HALL_WINDOW.md"):
    assert sha256((frozen / name).read_bytes()).hexdigest() == hashes[name], name
spec = importlib.util.spec_from_file_location("fortyeight_frozen", src)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
expected_outer = {
    "Q_split":396, "empty":88, "folded":30, "low_split":5,
    "mixed":402, "mixedL":104, "submersion":252, "wide":162,
}
outer, terminal = Counter(), Counter()
large_width = Counter()
large_width_with_y_ge_w = Counter()
fingerprint = sha256()
max_depth = 0
def record(a, A, x, z, s, lo, hi, reason, depth):
    global max_depth
    assert isinstance(x,F) and isinstance(z,F)
    assert 48 <= a <= A <= 64 and 1 <= x < z <= 400 and 1 <= s < 32
    assert F(s) <= lo < hi <= s+1
    assert reason in {"empty", "folded", "mixed", "mixedL", "submersion", "wide"}
    terminal[reason] += 1
    if reason == "wide" and s >= 20:
        large_width[s] += 1
        # A necessary condition for Y >= W in this entire rational box.
        # This is not an enumeration of integer triples inside a box.
        Lmax = A*(1+z)-2
        if (hi-s)*Lmax >= s*(s-1):
            large_width_with_y_ge_w[s] += 1
        assert hi > s

    max_depth = max(depth,max_depth)
    fingerprint.update(("\t".join(map(str,(a,A,x,z,s,lo,hi,reason,depth)))+"\n").encode())

def walk(a,A,x,z,s,depth=0):
    common=(a,A,x,z,s)
    result=m.box(*common)
    if result:
        outer[result]+=1
        record(*common,F(s),F(s+1),result,depth)
        return
    # Test ratio subdivisions in the same order as the frozen verifier.
    if s==1:
        intervals=((F(1),F(8,5)),(F(8,5),F(2)))
        sub=[m.box(*common,lo,hi) for lo,hi in intervals]
        if all(sub):
            assert intervals[0][0]==1
            assert intervals[0][1]==intervals[1][0]
            assert intervals[1][1]==2
            outer["low_split"]+=1
            for (lo,hi),r in zip(intervals,sub): record(*common,lo,hi,r,depth)
            return
    if a==A and z-x<x/8:
        Q=[s+F(j,16) for j in range(17)]
        intervals=list(zip(Q,Q[1:]))
        sub=[m.box(*common,lo,hi) for lo,hi in intervals]
        if all(sub):
            assert Q[0]==s and Q[-1]==s+1 and all(lo<hi for lo,hi in intervals)
            outer["Q_split"]+=1
            for (lo,hi),r in zip(intervals,sub): record(*common,lo,hi,r,depth)
            return
    assert depth<21, common
    if A>a and (A+1)*x>a*z:
        mid=(a+A)//2
        assert a<=mid<A
        # Closed integer half-ranges; their adjacency covers all axes.
        walk(a,mid,x,z,s,depth+1)
        walk(mid+1,A,x,z,s,depth+1)
    else:
        mid=(x+z)/2
        assert x<mid<z
        # Closed rational half-ranges; equalities are deliberately tested twice.
        walk(a,A,x,mid,s,depth+1)
        walk(a,A,mid,z,s,depth+1)

start=time.monotonic()
m.construction()
nodes=[F(x) for x in (1,2,4,8,16,32,64,128,256,400)]
assert nodes[0]==1 and nodes[-1]==400 and 2*32+1>64
for s in range(1,32):
    for x,z in zip(nodes,nodes[1:]):
        walk(48,64,x,z,s)
assert dict(outer)==expected_outer, outer
assert sum(terminal.values()) == sum(outer.values())+15*outer["Q_split"]+outer["low_split"]
print(json.dumps({
    "outer":dict(sorted(outer.items())),
    "wide_s_ge_20":dict(sorted(large_width.items())),
    "wide_s_ge_20_not_excluding_Y_ge_W":dict(sorted(large_width_with_y_ge_w.items())),
    "terminal":dict(sorted(terminal.items())),
    "outer_total":sum(outer.values()),
    "terminal_total":sum(terminal.values()),
    "max_depth":max_depth,
    "leaf_stream_sha256":fingerprint.hexdigest(),
}, sort_keys=True))
assert fingerprint.hexdigest() == "7e09d7898a6c877eb5a9ff88010b3661ec98fc102464c0304644505da46ebb99"
