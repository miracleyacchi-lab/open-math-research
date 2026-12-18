#!/usr/bin/env python3
"""Exact scalar mirror of NearScan134 for a small reproducible width slice.
Lean will recheck each accepted offset rather than trusting this script."""
import json
from pathlib import Path
def rank(a,b,c):return (a*b*c+a+b+c-3)//(a+b+c-2)
def balanced(a,r):return [(i+1)*r//a-i*r//a for i in range(a)]
def pick(a,b,c):
    L=a+b-2; r=rank(a,b,c); M=balanced(a,r); s=balanced(a,r*(L+c)-a*b*c)
    d=[max(0,M[i]+M[(i+1)%a]-b) for i in range(a)]
    e=[max(0,c-M[g]-M[(g-1)%a]) for g in range(a)]
    N=[max(0,r-M[g]-M[(g-1)%a]) for g in range(a)]
    X=[e[g]*max(0,b-M[g])-N[g] for g in range(a)]
    for k in range(2,a-1):
        ok=True; pre=0; lo=-1000000; hi=1000000
        for i in range(a):
            g=(i+k)%a; j=(i-1)%a
            w=min(e[g],e[(g+1)%a])
            U=M[i]-(2*d[i]+3)
            if d[i]<2 or d[i]+2>w or U<0 or (U+w-1)//w>U//(d[i]+1) or M[i]+M[j]+s[g]+e[g]*(max(d[i],d[j])+1)>N[g]:
                ok=False;break
            pre+=M[i]*d[i]-X[g]-s[g]
            lo=max(lo,2-pre);hi=min(hi,M[i]*d[i]-2-pre)
            if lo>hi:ok=False;break
        if ok:return k,lo
    return None
out=[]; stats={}
for b in range(65,69):
    total=valid=0
    for a in range(13,25):
        L=a+b-2
        for c in range(L+5,2*L-5):
            r=rank(a,b,c); E=a*b-r
            assert E>3*b
            total+=1
            k=pick(a,b,c)
            if k is None:continue
            valid+=1
            out.append((a,b,c,k[0],k[1]))
    stats[b]=(valid,total)
assert stats[65]==(334,858),stats
print(stats, 'total certificates', len(out))
Path('PureFastCertified148.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
