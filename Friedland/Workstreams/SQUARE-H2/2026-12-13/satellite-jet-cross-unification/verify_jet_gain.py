#!/usr/bin/env python3
"""Exact one-satellite base and derivative-quotient rank replay."""
import numpy as np
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"satellite-ordinary-cross-unification"))
from verify import P,unit,tensor,rank,arr
def add(basis,row,drow=None):
    row=row.copy()%P
    if drow is not None:drow=drow.copy()%P
    for i in range(len(row)):
        a=int(row[i])
        if a==0:continue
        if i not in basis:
            inv=pow(a,-1,P)
            basis[i]=(row*inv%P,None if drow is None else drow*inv%P)
            return True,None
        r,dr=basis[i];row=(row-a*r)%P
        if drow is not None:drow=(drow-a*dr)%P
    return False,drow
def check(h,e):
    b=h+2;c=b+e
    A=np.eye(3,dtype=np.int64);Y=np.eye(b,dtype=np.int64);Z=np.eye(c,dtype=np.int64)
    points=[(arr([t*t,t,1]),Y[t-1],Z[t-1]) for t in range(1,h+1)]
    points += [(A[p],Y[h]+p*Y[h+1],Z[h]+p*Z[h+1]) for p in range(3)]
    base=[]
    for x,y,z in points:
        base += [tensor(w,y,z) for w in A]+[tensor(x,w,z) for w in Y]+[tensor(x,y,w) for w in Z]
    N=3*b*c;D0=h*(h-1)+2*h+e*(2*h+3)
    rb=rank(base,N);assert rb==N-D0,(h,e,rb,N-D0)
    sat={};der=[]
    for p,(x,y,z) in enumerate(points[h:]):
        dy=sum(Y[:3]) if p==2 else np.zeros(b,dtype=np.int64)
        dz=np.zeros(c,dtype=np.int64)
        rows=[(tensor(w,y,z),tensor(w,dy,z)+tensor(w,y,dz)) for w in A]
        rows += [(tensor(x,w,z),tensor(x,w,dz)) for w in Y[h:h+2]]
        rows += [(tensor(x,y,w),tensor(x,dy,w)) for w in Z[h:h+2]]
        for row,drow in rows:
            ok,rr=add(sat,row,drow)
            if not ok:der.append(rr)
    assert len(sat)==12 and len(der)==9
    rj=rank(base+der,N)
    assert rj==rb+3,(h,e,rj-rb)
    tests=[tensor(A[0],Y[t],Z[h+1]) for t in range(3)]
    rt=rank(base+tests,N)
    assert rt==rb+3 and rank(base+der+tests,N)==rb+3
    print('PASS',h,e,'base',rb,'derivative_gain',rj-rb,flush=True)
if __name__=='__main__':
    for h in (3,4,5):
        for e in (0,1,2):check(h,e)
    print('ALL_OK 9 local gain profiles')
