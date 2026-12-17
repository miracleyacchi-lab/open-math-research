#!/usr/bin/env python3
"""Exact checks for shifted square-class norm obstruction. See proof for completeness."""
from math import isqrt
from array import array
from time import monotonic

def N(x,i):
    a,b=0,1
    for _ in range(1,i): a,b=b,(x-2)*b-a+1
    k=2*b-1
    return x*k*(k+1)

def check_q(p,i,q,n):
    a,b=0,1;j=1
    while True:
        k=2*b-1;v=q*k*(k+1)
        if v>=n:
            assert v!=n or j<=i, ('COLLISION',p,i,q,j,n)
            return
        a,b=b,(q-2)*b-a+1;j+=1

def main():
    start=monotonic()
    cap=isqrt(4*3**23-1)
    assert 2*128*(128-66)>11664
    assert 2*3**9*(128-60)>11664*128
    assert 4*3**25<2000**4
    # r largest integer whose square divides p-4, so d=(p-4)/r^2 squarefree.
    root=array('H',[1])*(cap-3)
    for r in range(2,isqrt(cap-4)+1):
        rr=r*r
        for x in range(rr,cap-3,rr):root[x]=r
    first=smallpairs=0
    for p in range(6,128):
        r=root[p-4];d=(p-4)//(r*r)
        i=11
        while True:
            n=N(p,i)
            if n>=11664*p**21:break
            first+=1
            for s in range(1,r):
                q=4+d*s*s
                if q>=5:smallpairs+=1;check_q(p,i,q,n)
            i+=1
    print('small p',dict(first_rows=first,pairs=smallpairs),flush=True)
    # For p>=128, only i=11 remains; necessary q>p/3.
    midpairs=0
    for p in range(128,2000):
        r=root[p-4];d=(p-4)//(r*r);n=N(p,11)
        for s in range(1,r):
            q=4+d*s*s
            if 3*q<=p:continue
            midpairs+=1;check_q(p,11,q,n)
    print('mid p',dict(first_rows=2000-128,pairs=midpairs),flush=True)
    # For p>=2000, j must be exactly 12. Residue checks are necessary filters only.
    mods=(11,13,17,19,23)
    residues=[([N(x,11)%m for x in range(m)],[N(x,12)%m for x in range(m)]) for m in mods]
    candidates=exact=rows=0
    for p in range(2000,cap+1):
        r=root[p-4]
        if r==1:continue
        d=(p-4)//(r*r);rows+=1
        n=None
        for s in range(1,r):
            q=4+d*s*s
            if 3*q<=p:continue
            candidates+=1
            if any(R[p%m]!=S[q%m] for m,(R,S) in zip(mods,residues)):continue
            if n is None:n=N(p,11)
            exact+=1
            assert n!=N(q,12),('COLLISION',p,11,q,12)
    print('large p',dict(pcap=cap,nontrivial_shift_rows=rows,pairs=candidates,exact_comparisons=exact),flush=True)
    print('PASS',round(monotonic()-start,3),'seconds',flush=True)
if __name__=='__main__':main()
