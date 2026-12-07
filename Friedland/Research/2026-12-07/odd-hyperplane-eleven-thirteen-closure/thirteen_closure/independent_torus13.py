#!/usr/bin/env python3
"""Independent coefficient-wise local equation replay; imports no generator."""
from pathlib import Path
import json,hashlib
import numpy as np

HERE=Path(__file__).resolve().parent
C=json.loads((HERE/'torus13_certificate.json').read_text())
a,h,k,p=(C[x] for x in ('a','h','k','p'));n=h+2
assert (a,h,k,p)==(13,6,4,1009)
free=[(i,j,l) for i in range(a) for j in range(h) for l in range(h)
      if not (j==l and j<k) and not (i<k and (j==i or l==i))]
assert [i*h*h+j*h+l for i,j,l in free]==C['core_free_columns']
border=[(i,j,l) for i in range(a) for j in range(n) for l in range(n) if j<2 or l<2]
variables=border+[(i,j+2,l+2) for i,j,l in free]

def echelon(M,order):
    A=np.asarray(M,dtype=np.int64).copy()%p;row=0;piv=[]
    for col in order:
        choices=np.flatnonzero(A[row:,col])
        if not len(choices):continue
        pivot=row+int(choices[-1]);A[[row,pivot]]=A[[pivot,row]]
        A[row]=A[row]*pow(int(A[row,col]),-1,p)%p
        inds=np.flatnonzero(A[:,col]);inds=inds[inds!=row]
        A[inds]=(A[inds]-A[inds,col,None]*A[row])%p
        row+=1;piv.append(col)
        if row==len(A):break
    return A,row,piv

results=[]
for bi,B in enumerate(C['blocks']):
    rows=[]
    for b in range(a):
        x=[B['first_basis'][i][b] for i in range(a)]
        y=[1,B['t'][b]]+B['y_tails'][b]
        z=[1,B['s'][b]]+B['z_tails'][b]
        for v in range(a):rows.append([y[j]*z[l] if i==v else 0 for i,j,l in variables])
        for v in range(n):rows.append([x[i]*z[l] if j==v else 0 for i,j,l in variables])
        for v in range(n):rows.append([x[i]*y[j] if l==v else 0 for i,j,l in variables])
    for x,Y,Z in C['marks']:
        y,z=[0,0]+Y,[0,0]+Z
        for v in (0,1):rows.append([x[i]*z[l] if j==v else 0 for i,j,l in variables])
        for v in (0,1):rows.append([x[i]*y[j] if l==v else 0 for i,j,l in variables])
    E,rk,_=echelon(rows,range(len(border)-1,-1,-1))
    assert rk==len(border)==364
    R,srank,_=echelon(E[rk:,rk:],range(len(free)))
    assert srank==3
    assert R[:3].tolist()==B['schur_rows']
    minors=[]
    for gi,g in enumerate(C['groups']):
        if len(g)==3:
            v=R[:3,g]
            d=int(v[0,0]*(v[1,1]*v[2,2]-v[1,2]*v[2,1])-v[0,1]*(v[1,0]*v[2,2]-v[1,2]*v[2,0])+v[0,2]*(v[1,0]*v[2,1]-v[1,1]*v[2,0]))%p
            assert d!=0;minors.append(d)
        else:
            assert len(g)==1
            chosen=next(j for j in range(3) if R[j,g[0]])
            minors.append(dict(row=chosen,entry=int(R[chosen,g[0]])))
    results.append(dict(block=bi,border_rank=rk,schur_rank=srank,groups=len(minors),minors=minors))
    print('INDEPENDENT_REVERSED_BORDER_REPLAY_PASS',bi,rk,srank,len(minors),flush=True)
out=dict(certificate_sha256=hashlib.sha256((HERE/'torus13_certificate.json').read_bytes()).hexdigest(),
         basis='coefficient-wise literal arms, last-pivot reverse-border elimination',results=results)
(HERE/'independent_torus13_results.json').write_text(json.dumps(out,indent=2)+'\n')
print('ALL_TORUS13_REPLAY_PASS',len(results),flush=True)
