"""Independent trial-division regression, small full source profiles, integer products."""
from math import prod,isqrt
from itertools import product, combinations
import json
from collections import Counter

def factor(n):
    out={};p=2
    while p*p<=n:
        while n%p==0:out[p]=out.get(p,0)+1;n//=p
        p=3 if p==2 else p+2
    if n>1:out[n]=out.get(n,0)+1
    return out
counts=Counter()
for n in range(5,33):
    N=2**n+1;f=factor(N);P=[p for p in f if f[p]==1 and p!=5]
    for r in range(2,len(P)+1):
        for roots in combinations(P,r):
            P0=prod(roots);C=N//P0
            for t in range(1, min(p.bit_length()-1 for p in roots)+1):
                if min(roots)<=2**t:continue
                d=n-r*t
                for ds in product((1,3,5,7),repeat=r):
                    M=[p+z for p,z in zip(roots,ds)];Q=prod(M)
                    if (Q-P0)*2**t>=P0:continue
                    counts['profiles']+=1
                    h=[];B=[]
                    for x in M:
                        u=0
                        while x%2==0:u+=1;x//=2
                        h.append(u);B.append(x)
                    old=C*prod(B);L=0
                    while 2**(t+L)<old:L+=1
                    assert d>=1 and C*prod(ds)<=2**d
                    if C==1 and r%2==0 and all(z==1 for z in ds):
                        counts['exceptional']+=1;continue
                    assert min(h)<=d
                    # Check positive elimination for every coordinate, not just a minimizer.
                    for p,z,b,k in zip(roots,ds,B,h):
                        U=z*2**max(0,t-k);V=b*2**max(0,k-t)
                        assert (2**d*U**r+V**r)%p==0
                        counts['eliminations']+=1
                    assert (r-1)*(t-d-1)<r*(2*d+L+1)
                    assert t<d+1+r*(d+max(1,L))
                    if old==2**t+1 and C>1:
                        assert t<=4*d and (r!=2 or t<=3*d)
                        counts['fixed_X_same_core']+=1
print(json.dumps(dict(counts),sort_keys=True))
