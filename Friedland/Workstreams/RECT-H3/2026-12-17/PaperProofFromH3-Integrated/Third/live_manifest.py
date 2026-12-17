#!/usr/bin/env python3
"""Reconcile THIRD finite endpoints with the stricter master row 3, no rank replay."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys
src=Path(sys.argv[1]).read_bytes()
assert sha256(src).hexdigest()=="7462636b627642e25ea980349382034ea4e4f50bf059f6e67d27816ba9ff11d6"
n=Counter(); triples=Counter(); endpoints=[]; tails=0
for row in src.decode().splitlines():
    a,b,E,cmin,cmax,x=map(int,row.split()[:6])
    label=row.split()[6]
    L=a+b-2
    assert 9<=a<=b<=64 and 2*b<E<=3*b and L<cmin<=cmax
    lo=max(cmin,L+5)
    if a<13 or lo>cmax: continue
    stop = cmax if label in ("normal","positive","divisible") else x
    tails+=max(0,cmax-max(lo-1,stop))
    if stop<lo: continue
    n[label]+=1; triples[label]+=stop-lo+1
    if label=="rank":endpoints.append(f"{a} {b} {x}\n")
# This independent count checks the restricted case set, not their ranks.
target=set()
for a in range(13,65):
    for b in range(a,65):
        L=a+b-2
        for c in range(L+5,(a-1)*(b-1)):
            E=(a*b*L)//(L+c)
            if 2*b<E<=3*b:target.add((a,b,c))
assert len(target)==sum(triples.values())+tails
covered=set()
for row in src.decode().splitlines():
    a,b,E,cmin,cmax,x=map(int,row.split()[:6])
    if a>=13:
        covered.update((a,b,c) for c in range(max(cmin,a+b+3),cmax+1))
assert covered==target
print("master row 3 finite strip: intervals by live prefix",sorted(n.items()))
print("master row 3 finite strip: all triples",len(target),"reduced tails",tails)
print("BAND endpoints needed directly by master row 3",len(endpoints),
      "matching prefix triples",triples["rank"])
print("live BAND request SHA256",sha256(''.join(endpoints).encode()).hexdigest())
