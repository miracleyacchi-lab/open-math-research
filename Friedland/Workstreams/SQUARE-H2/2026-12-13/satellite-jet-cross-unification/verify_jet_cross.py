#!/usr/bin/env python3
"""Exact three-satellite ordered anchor-cross checks; other sectors separate."""
import numpy as np
from verify_jet_gain import P,unit,tensor,rank,arr,add
def check(h):
    q=3;b=h+2*q
    A=np.eye(3,dtype=np.int64);Y=np.eye(b,dtype=np.int64)
    anchors=[(arr([t*t,t,1]),Y[t-1],Y[t-1]) for t in range(1,h+1)]
    sats=[[(A[p],Y[h+2*s]+p*Y[h+2*s+1],Y[h+2*s]+p*Y[h+2*s+1]) for p in range(3)] for s in range(q)]
    allpts=anchors+[p for group in sats for p in group]
    mask=np.array([((i<h)!=(j<h)) for l in range(3) for i in range(b) for j in range(b)])
    def cut(v):return v[mask]
    base=[]
    for x,y,z in allpts:
        base += [cut(tensor(w,y,z)) for w in A]+[cut(tensor(x,w,z)) for w in Y]+[cut(tensor(x,y,w)) for w in Y]
    N=int(sum(mask));rb=rank(base,N);assert N-rb==2*h*q
    left=[[] for _ in range(q)] if h==3 else [[0],[1],[2]] if h==4 else [[0,3],[1,4],[2,3]]
    der=[];probes=[]
    for s,group in enumerate(sats):
        sel=[t for t in range(h) if t not in left[s]];assert len(sel)==3
        sat={}
        for p,(x,y,z) in enumerate(group):
            dy=sum(Y[t] for t in sel) if p==2 else np.zeros(b,dtype=np.int64)
            dz=np.zeros(b,dtype=np.int64)
            rows=[(tensor(w,y,z),tensor(w,dy,z)+tensor(w,y,dz)) for w in A]
            rows += [(tensor(x,w,z),tensor(x,w,dz)) for w in Y[h+2*s:h+2*s+2]]
            rows += [(tensor(x,y,w),tensor(x,dy,w)) for w in Y[h+2*s:h+2*s+2]]
            for row,drow in rows:
                ok,rr=add(sat,row,drow)
                if not ok:der.append(cut(rr))
        assert len(sat)==12
        probes.append((Y[h+2*s+1],sum(Y[t] for t in sel)))
    assert rank(base+der,N)==rb+3*q
    if h>=4:
        y=sum(Y[h+2*s+1] for s in range(q));z=sum(Y[:3]);probes += [(y,z),(z,y)]
    if h==5:
        y=Y[h]+Y[h+3]+Y[h+5];z=Y[3]+Y[4];probes += [(y,z),(z,y)]
    assert len(probes)==2*h-3
    rows=base+der
    for i,(y,z) in enumerate(probes,1):
        rows += [cut(tensor(x,y,z)) for x in A]
        assert rank(rows,N)==rb+3*q+3*i,(h,i,rank(rows,N),rb+3*q+3*i)
    assert rank(rows,N)==N
    print('PASS',h,'base',rb,'jet_gain',3*q,'prefixes',len(probes),flush=True)
if __name__=='__main__':
    for h in (3,4,5):check(h)
    print('ALL_OK 3 cross jet profiles; 15 prefixes')
