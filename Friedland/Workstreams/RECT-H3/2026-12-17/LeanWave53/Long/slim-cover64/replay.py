"""Exact rational witness for a 3-exit FORTYEIGHT residual cover.
No imports from an unaudited branch. Reads only the indicated frozen paper file.
Usage: python3 replay.py /path/to/open-math-research
"""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import csv, functools, hashlib, subprocess, sys
if not __debug__:
    raise SystemExit("Assertions must be enabled")
if len(sys.argv) != 2:
    raise SystemExit("usage: python3 replay.py /path/to/open-math-research")
repo = sys.argv[1]
here = Path(__file__).resolve().parent
rev = "58927f725f961e631b70391e5c009c50cb93fe14"
term = "406860f29b06ae98dba887dbedf753496ea0803d"
prefix = "Friedland/Workstreams/RECT-H3/2026-12-16/fortyeight-and-hall-windows/"
def show(tag, name):
    return subprocess.check_output(["git", "-C", repo, "show", tag+":"+prefix+name])
src = show(rev,"fortyeight.py")
assert hashlib.sha256(src).hexdigest() == "fd8a6ef0d6e18dd92fbf3fbf1cf443dee4e7b0008155200a15e9b48856486a4b"
assert src == show(term,"fortyeight.py")
ns = {"__name__":"frozen"}
exec(compile(src,"fortyeight.py","exec"),ns)
ns["construction"]()
box = functools.lru_cache(maxsize=None)(ns["box"])
# A direct cover, not a replay of how the witness was found.
# X intervals are closed; Q intervals are left-open and right-closed.
tags = Counter()
rows = set()
with (here/"boxes.tsv").open() as f:
    for item in csv.DictReader(f,delimiter="\t"):
        row=tuple(con(item[key]) for con,key in zip(
            (int,int,F,F,int,F,F), ("a","A","x","z","s","lo","hi")))
        a,A,x,z,s,lo,hi=row
        assert 48<=a<=A<=64 and 1<=x<z<=400 and 1<=s<=31 and s<=lo<hi<=s+1
        assert row not in rows
        tag=box(*row)
        assert tag==item["exit"] and tag in ("empty","submersion","mixed","wide")
        tags[tag]+=1
        rows.add(row)
assert tags == Counter(mixed=301,submersion=250,wide=180,empty=10)
assert len(rows)==741
print("Unmodified box tests:",len(rows),sorted(tags.items()))

strips=0
segments=0
for a in range(48,65):
    for s in range(1,32):
        rects=[(x,z,l,h) for u,v,x,z,t,l,h in rows if u<=a<=v and t==s]
        xs=sorted({1,400}|{x for x,_,_,_ in rects}|{z for _,z,_,_ in rects})
        for left,right in zip(xs,xs[1:]):
            q=F(s)
            intervals=sorted((l,h) for x,z,l,h in rects if x<=left and right<=z)
            for l,h in intervals:
                assert l<=q, ("gap",a,s,left,right,q,l)
                q=max(q,h)
            assert q==s+1, ("incomplete",a,s,left,right,q)
            segments+=1
        strips+=1
print("Continuous closed aspect interval [1,400] and (s,s+1] ratio checked.")
print("Axis/layer pairs:",strips,"closed aspect segments:",segments)
print("PASS: mixedL and folded not used. Geometric implications and Lean proof remain separate.")
