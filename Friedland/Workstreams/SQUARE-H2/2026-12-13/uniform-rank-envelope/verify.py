#!/usr/bin/env python3
"""Reproduce uniform envelope coverage and enumerate the original rank cost."""
from pathlib import Path
import csv, hashlib, sys
from collections import Counter
def pack(S,G):
    assert S>=0 and S%2==0
    q,t=divmod(S//2,G*(G-1)//2)
    dp=[0]
    for i in range(1,t+1):
        dp.append(min(g+dp[i-g*(g-1)//2] for g in range(2,G)
                      if g*(g-1)//2<=i))
    return q*G+dp[t]
def test(a,m,G):
    L=2*m-2; D=a+L; r=(a*m*m+D-1)//D
    v=m*m-r; sigma=r*D-a*m*m; eps=a*v%2
    bs=[0]+[2*i+a%2 for i in range(1,a//2+1)]
    Ns=[0]+[b*v//L for b in bs[1:-1]]+[r]
    Ss=[0]+[b*v-n*L+eps for b,n in zip(bs[1:-1],Ns[1:-1])]+[0]
    ks=[y-x for x,y in zip(Ns,Ns[1:])]
    us=[m-k for k in ks[a%2:]]
    U=max(us); K=min(ks[a%2:]); H=2*G-2; J=2*G
    Ps=[pack(s,G) for s in Ss]; B=max(Ps); r0=r-B
    if any(s<0 or s>L or s%2 for s in Ss) or min(us)<0 or B>K or K<H or H>m or 2*(m+U)<3*H:
        return None
    if r0-m < max(0,U*U+(2*G-1)*U+G*G-G,H*(m+U)-3*H*H//4-U,H*(2*G-1+2*U)-U):
        return None
    if a%2:
        if not (m<=ks[0] and 2*ks[0]<=3*m-2 and ks[0]<=r0):
            return None
        if B and not (J<m and r0>=3*m+2 and (J*(2*m-J)<=r0 or
            (r0>=4*m-4 and max(J*(2*m-J)+4,J*(2*(m-1)-J)+2*(m-1))<=3*(r0-m)))):
            return None
    assert sum(ks)==r and eps<=sigma
    pairs=tuples=0
    for i,k in enumerate(ks):
        assert Ps[i]<=k
        assert (bs[i+1]-bs[i])*v+Ss[i]<=k*L+Ss[i+1]
        if a%2 and i==0:
            continue
        pairs+=1; u=m-k; E=r-Ps[i+1]-k
        assert (u+G)**2-G<=E
        for c in range(min(k,H)+1):
            for x in range(min(H-c,k-c,u)+1):
                for y in range(min(H-c-x,k-c,u)+1):
                    for z in range(min(H-c-x-y,u-x,u-y)+1):
                        tuples+=1
                        cost=((2*G-1)*c+2*c*u+x*(k-c+u-x)+y*(k-c+u-y)
                              +y*x+y*(u-x)+(u-y)*x+z*(2*u-y-x-z))
                        assert cost<=E
    return pairs,tuples
def main(root):
    src=root/"Friedland/Workstreams/SQUARE-H2/2026-12-13/refined-uniform-bands/remaining.csv"
    raw=src.read_bytes()
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()=="72726eb6b696313c7ea241867bba60fda643c7ca"
    rows=[(int(x["a"]),int(x["m"])) for x in csv.DictReader(raw.decode().splitlines())]
    hits=[]; misses=[]; pairs=tuples=0
    for a,m in rows:
        for G in range(2,7):
            ans=test(a,m,G)
            if ans is not None:
                hits.append((a,m,G)); pairs+=ans[0]; tuples+=ans[1]
                break
        else:
            misses.append((a,m))
    counts=Counter(g for a,m,g in hits)
    assert (len(rows),len(hits),len(misses),pairs,tuples)==(312,197,115,2007,311290)
    assert counts=={2:23,3:67,4:105,5:2}
    assert sum(a%2 for a,m,g in hits)==85
    print("ALL_OK",len(hits),"covered",len(misses),"remaining",pairs,"pairs",tuples,"rank tuples",dict(counts))
    print("Remaining a,m:",misses)
if __name__=="__main__":
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path.cwd())
