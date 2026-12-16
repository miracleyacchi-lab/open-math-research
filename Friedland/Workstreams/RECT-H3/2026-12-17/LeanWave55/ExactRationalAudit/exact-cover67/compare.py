"""Exact rational witness for replacing all long-singleton leaves.
No imports from an unaudited branch. Reads only the indicated frozen paper file.
Usage: python3 compare.py /path/to/open-math-research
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
from exact import build
ns=build(src)
ns["construction"]()
box = functools.lru_cache(maxsize=None)(ns["box"])
ns["box"] = box
ns["counts"] = Counter()
frozen = Counter(Q_split=396,empty=88,folded=30,low_split=5,mixed=402,mixedL=104,submersion=252,wide=162)
roots = [(48,64,F(x),F(z),s) for s in range(1,32)
         for x,z in [(1,2),(2,4),(4,8),(8,16),(16,32),(32,64),(64,128),(128,256),(256,400)]]
for root in roots:
    ns["split"](*root)
assert ns["counts"] == frozen

def leaves(a,A,x,z,s,depth=0):
    r = box(a,A,x,z,s)
    if s == 1 and not r and box(a,A,x,z,s,1,F(8,5)) and box(a,A,x,z,s,F(8,5),2):
        r = "low_split"
    if not r and a == A and z-x < x/8 and all(box(a,A,x,z,s,s+F(j,16),s+F(j+1,16)) for j in range(16)):
        r = "Q_split"
    if r:
        yield (a,A,x,z,s),r
        return
    assert depth < 21
    if A>a and (A+1)*x>a*z:
        m=(a+A)//2
        assert a<=m<A
        yield from leaves(a,m,x,z,s,depth+1)
        yield from leaves(m+1,A,x,z,s,depth+1)
    else:
        m=(x+z)/2
        assert x<m<z
        yield from leaves(a,A,x,m,s,depth+1)
        yield from leaves(a,A,m,z,s,depth+1)
rows = [v for root in roots for v in leaves(*root)]
assert Counter(r for _,r in rows) == frozen
assert len(dict(rows)) == len(rows) == 1439
print("Original: 1439 leaves with nested subdivisions",sorted(frozen.items()))

extra={}
with (here/"cuts.tsv").open() as f:
    for row in csv.DictReader(f,delimiter="\t"):
        key=tuple(conv(row[field]) for conv,field in zip((int,int,F,F,int),("a","A","x","z","s")))
        assert key not in extra
        extra[key]=(row["before"],row["axis"],[F(t) for t in row["cuts"].split(",")],
                    row["after"].split(","))
assert len(extra)==500
old_inputs=[]
new_inputs=[]
old=Counter()
new=Counter()
replacement=Counter()
axes=Counter()
compressed=Counter()
allowed={"empty","wide","folded","mixed","submersion"}
for key,branch in rows:
    a,A,x,z,s=key
    def result(l,r):
        assert s<=l<r<=s+1
        y=box(a,A,x,z,s,l,r)
        assert y
        return y
    if branch=="Q_split":
        old_inputs.extend(key+(s+F(j,16),s+F(j+1,16)) for j in range(16))
        old.update(result(s+F(j,16),s+F(j+1,16)) for j in range(16))
    elif branch=="low_split":
        assert s==1
        p=[result(F(1),F(8,5)),result(F(8,5),F(2))]
        assert set(p)<=allowed
        short=[key+(1,F(8,5)),key+(F(8,5),2)]
        old_inputs.extend(short)
        new_inputs.extend(short)
        old.update(p)
        new.update(p)
        continue
    else:
        assert branch==result(F(s),F(s+1))
        old_inputs.append(key+(1,999))
        old[branch]+=1
    if branch in allowed:
        new_inputs.append(key+(1,999))
        new[branch]+=1
        continue
    assert branch in {"mixedL","Q_split"}
    prior,axis,cuts,after=extra.pop(key)
    assert prior==branch
    assert cuts and all(l<r for l,r in zip(cuts,cuts[1:]))
    if axis=="Q":
        assert s<cuts[0] and cuts[-1]<s+1 and all((t*16).denominator==1 for t in cuts)
        t=[F(s)]+cuts+[F(s+1)]
        new_inputs.extend(key+(l,r) for l,r in zip(t,t[1:]))
        finals=[result(l,r) for l,r in zip(t,t[1:])]
    else:
        assert axis=="a" and len(cuts)==1 and cuts[0].denominator==1
        m=int(cuts[0])
        assert a<=m<A
        new_inputs.extend([(a,m,x,z,s,1,999),(m+1,A,x,z,s,1,999)])
        finals=[box(a,m,x,z,s),box(m+1,A,x,z,s)]
    assert finals==after and set(finals)<=allowed
    if branch=="mixedL":
        assert len(finals)==2
        axes[axis]+=1
        replacement.update(finals)
    else:
        assert axis=="Q"
        compressed[len(finals)]+=1
    new.update(finals)
assert len(old_inputs)==7384 and len(new_inputs)==1950
assert not extra
assert old==Counter(wide=3221,submersion=2578,mixed=834,empty=617,mixedL=104,folded=30)
assert axes==Counter(Q=62,a=42) and replacement==Counter(mixed=137,wide=66,empty=5)
assert compressed==Counter({2:391,3:4,4:1})
assert sum(new.values())==1950 and set(new)==allowed
print("Original expanded:",sum(old.values()),sorted(old.items()))
print("Replacement of 104 mixedL: cuts",sorted(axes.items()),"outputs",sorted(replacement.items()))
print("Replacement of 396 Q_split: number of children",sorted(compressed.items()))
print("Revised expanded:",sum(new.values()),sorted(new.items()))
print("PASS: no revised leaf uses mixedL. Arithmetic cover check only; no geometric proof or Lean check.")
