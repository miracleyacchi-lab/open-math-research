"""Replay classify.py with a second cutoff and cross-check the known matrices."""
from pathlib import Path
from fractions import Fraction
base=Path(__file__).with_name('classify.py')
if not __debug__: raise RuntimeError("Do not use -O")
src=base.read_text()
assert src.count("b=20")==1 and src.count(",20):")==1
src=src.replace("b=20","b=24").replace(",20):",",b):")
src=src.replace("assert counts['candidate']==counts['excluded79']==1","assert counts['candidate']==0")
scope={}
exec(compile(src,"second-cutoff","exec"),scope)
assert scope["counts"]==dict(states=129423,first=281172,**{"try":25070})
factor=scope["factorint"]
val=scope["val"]

def rank(rows):
    pivots={}
    for line in rows:
        v=list(map(Fraction,line))
        for i,w in sorted(pivots.items()):
            v=[x-v[i]*y for x,y in zip(v,w)]
        if any(v):
            i=next(j for j,x in enumerate(v) if x)
            pivots[i]=[x/v[i] for x in v]
    return len(pivots)

def stats(n,f):
    assert n==2**val(n,2)*prod(p**e for p,e in f.items())
    assert all(factor(p)=={p:1} for p in f)
    t=[p**e for p,e in f.items()]
    assert (2**val(n,2)+1)*prod(v+1 for v in t)==2*n
    C=[[val(v+1,p) for p in f] for v in t]
    E=sum(any(x and any(C[j]) for j,x in enumerate(line)) for line in C)
    print(n,len(t),rank(C),E,sum(bool(x) for row in C for x in row),sum(map(sum,C)),max(map(max,C)))
from math import prod
for n in [6,60,90,87360,146361946186458562560000]:
    stats(n,factor(n>>val(n,2)))
