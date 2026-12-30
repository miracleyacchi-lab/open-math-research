"""Close all odd cofactors for a specified binary-side solution."""
from math import prod
from functools import lru_cache

if not __debug__:raise RuntimeError("assertions required")

@lru_cache(500000)
def fac(q):
    assert q>=1 and q%2
    n=q;v={}
    i=3
    while i*i<=n:
        while n%i==0:
            n//=i;v[i]=v.get(i,0)+1
        i+=2
    if n>1:v[n]=1
    return v
def solve(L,forbid,front=None,threshold=0):
    assert L>1
    G=fac(L)
    # +: need future bases. -: need future supply
    sols=[];n=0;mx=0
    def rec(V,W,h,D,last,seen,T):
        nonlocal n,mx
        n+=1
        if n>2000000 and front is None:raise ValueError('limit',L,n,mx,T)
        if set(D)&forbid:return
        if V==W<<h:
            if h==0:
                assert not any(D.values())
                sols.append(T)
            return
        if V>W<<h or h==0:return
        must={r:k for r,k in D.items() if k>0}
        if len(must)>h:return
        delta=(W<<h)-V
        hi=(h*(W<<h))//delta
        lo=max(V//delta,last+1)
        if lo>hi:return
        for r,j in must.items():
            if r in seen:return
        if h==1:
            if V%delta:return
            span=[V//delta]
        elif len(must)==h:
            span=[]
            for r,j in must.items():
                t=r**max(j,1+(r in G))
                while t<=hi:
                    if t>=lo:span.append(t)
                    t*=r
        else:
            mx=max(mx,hi-lo)
            if front is not None and hi-lo>threshold:
                front.add(tuple(sorted(r for r in D if r<=67)))
                return
            if hi-lo>3000000:raise ValueError('span',L,n,mx,T,D,h,lo,hi)
            span=range(lo|1,hi+1,2)
        for q in span:
            if q<3 or q%2==0:continue
            a=fac(q)
            if len(a)!=1:continue
            r,e=next(iter(a.items()))
            if r in seen or e<must.get(r,0) or (e==1 and r in G):continue
            b=(q+1)&-(q+1);k=b.bit_length()-1
            if k>h:continue
            H=D.copy();H[r]=H.get(r,0)-e
            for t,v in fac((q+1)//b).items():H[t]=H.get(t,0)+v
            rec(V*((q+1)//b),W*q,h-k,H,q,seen|{r},T+(q,))
    rec(L,1,L.bit_length(),dict(G),1,set(),())
    return n,mx,sols


def prior_bases(L):
    # A deliberately coarse cover. No incomplete branch is discarded.
    assert L in (243,405)
    front=set()
    states,_,sols=solve(L,set(),front,15000 if L==243 else 1200)
    for T in sols:
        front.add(tuple(sorted(r for t in T for r in fac(t) if r<=67)))
    assert front
    keep=[]
    for m in sorted(front,key=lambda w:(len(w),w)):
        assert set(fac(L))<=set(m)
        if not any(set(v).issubset(m) for v in keep):
            keep.append(m)
    if L==405:
        assert all(7 in s for s in keep)
        keep=[(3,5,7)]
    return states,sorted(keep)
