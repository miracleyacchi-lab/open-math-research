#!/usr/bin/env python3
"""Exact regression of symbolic square joint templates (h=3,4,5;j=0,1,2).
All rows are literal tangent rows and their genuine divided dependencies,
restricted to the joint sector. Arithmetic is modulo 1009.
"""
import sys
from pathlib import Path
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"satellite-jet-cross-unification"))
from verify_jet_gain import P, tensor, rank, arr, add

TRIANGLES={3:[(1,2,3),(3,2,1)],4:[(1,2,3),(2,1,4),(3,4,1),(4,3,2)],5:[(1,2,3),(1,4,5),(2,4,1),(3,2,5),(5,3,1),(5,4,2)]}

def check(h,j):
    b=h+2*j; A=np.eye(3,dtype=np.int64);Y=np.eye(b,dtype=np.int64)
    e=lambda t:Y[t-1]
    u=lambda s:Y[h+2*s+1]
    w=lambda s:Y[h+2*s]
    anchors=[(arr([t*t,t,1]),e(t),e(t)) for t in range(1,h+1)]
    sats=[[(A[p],w(s)+p*u(s),w(s)+p*u(s)) for p in range(3)] for s in range(j)]
    # Joint sector: anchor diagonal and both ordered anchor/satellite crosses.
    # Other sectors are handled by independent generic polynomial opens.
    mask=np.array([(i<h or k<h) for l in range(3) for i in range(b) for k in range(b)])
    cut=lambda v:v[mask]
    base=[]
    for x,y,z in anchors+[p for group in sats for p in group]:
        base += [cut(tensor(v,y,z)) for v in A]+[cut(tensor(x,v,z)) for v in Y]+[cut(tensor(x,y,v)) for v in Y]
    N=int(sum(mask));rb=rank(base,N);assert N-rb==h*(h-1)+2*h*j
    residual=({3:[[],[]],4:[[1],[2]],5:[[3,4],[1,2]]}[h])[:j]
    der=[];probes=[]
    for s,group in enumerate(sats):
        sel=[t for t in range(1,h+1) if t not in residual[s]];assert len(sel)==3
        sat={}
        for p,(x,y,z) in enumerate(group):
            dy=sum(e(t) for t in sel) if p==2 else np.zeros(b,dtype=np.int64)
            rows=[(tensor(v,y,z),tensor(v,dy,z)) for v in A]
            rows += [(tensor(x,v,z),np.zeros(3*b*b,dtype=np.int64)) for v in Y[h+2*s:h+2*s+2]]
            rows += [(tensor(x,y,v),tensor(x,dy,v)) for v in Y[h+2*s:h+2*s+2]]
            for row,drow in rows:
                ok,rr=add(sat,row,drow)
                if not ok:der.append(cut(rr))
        assert len(sat)==12
        probes.append((u(s),sum(e(t) for t in sel)))
    assert rank(base+der,N)==rb+3*j
    D=N-rb-3*j
    tris=TRIANGLES[h] if h!=5 or j else TRIANGLES[h][:-1]
    probes += [(e(i)+e(k),e(k)+e(l)) for i,k,l in tris]
    if h==4 and j==1:
        probes.append((e(1)+w(0),e(1)+u(0)))
    elif h==4 and j==2:
        probes.append((e(1)+e(2)+w(0)+w(1),e(1)+e(2)+u(0)+u(1)))
    elif h==5 and not j:
        probes += [(e(5)+e(3),e(4)+e(2)),(e(4),e(2)+e(3))]
    elif h==5 and j:
        probes += [(e(3)+u(0),e(4)+u(0)),(e(4)+u(0),e(3)+u(0))]
        if j==2:
            probes.append((e(1)+e(2)+w(1),e(1)+e(2)+u(1)))
    rows=base+der
    for i,(y,z) in enumerate(probes,1):
        rows += [cut(tensor(x,y,z)) for x in A]
        assert rank(rows,N)==min(N,rb+3*j+3*i),(h,j,i,rank(rows,N),min(N,rb+3*j+3*i))
    if len(probes)<(D+2)//3:
        assert len(probes)==D//3 and N-rank(rows,N)==1
        # A nonzero conormal is detected by some coordinate pair.
        for y in Y:
            for z in Y:
                addrows=[cut(tensor(x,y,z)) for x in A]
                if rank(rows+addrows,N)==N:
                    rows+=addrows;probes.append((y,z));break
            else:continue
            break
    assert len(probes)==(D+2)//3 and rank(rows,N)==N,(h,j,len(probes),D,rank(rows,N),N)
    print('PASS',h,j,'base',rb,'jet_gain',3*j,'deficit',D,'prefixes',len(probes),flush=True)
    return len(probes)

if __name__=='__main__':
    total=sum(check(h,j) for h in (3,4,5) for j in (0,1,2))
    print('ALL_OK 9 square joint profiles;',total,'prefixes')
