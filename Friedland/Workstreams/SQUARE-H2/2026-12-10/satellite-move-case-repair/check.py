"""Exact regression of the repaired cases and an existing square anchor.
Run from anywhere; supply the archived a9_m9_h3_k3_p1009_trial0.txt.
No new random factors, floating-point rank, or dense output files.
"""
import sys
from pathlib import Path
from collections import Counter
import numpy as np

def home(n,k,i,j):
    if i==0 and j==0:return 2*n*n+n-1
    if i==0 or j==0:
        u=max(i,j);return 2*n*n+u if k<u else n*n+i*n+j
    return 2*n*n+i if i==j and k<i else i*n+j

c=Counter()
for n in range(1,41):
    for i in range(n):
        for j in range(n):
            for k in range(i):
                assert home(n,k,i,j)<=home(n,k,0,j)
                c['left '+('anchor' if j==0 else 'diagonal' if i==j else 'jet' if k<j else 'late')]+=1
            for k in range(j):
                assert home(n,k,i,j)<=home(n,k,i,0)
                c['right '+('anchor' if i==0 else 'diagonal' if i==j else 'jet' if k<i else 'late')]+=1
print('move cases',dict(sorted(c.items())),sum(c.values()))
raw=list(map(int,Path(sys.argv[1]).read_text().split()))
a,m,r,p=raw[:4]; assert (a,m,r,p)==(9,9,30,1009)
f=np.array(raw[4:],dtype=np.int64).reshape(r,a+2*m)
assert np.all((0<=f)&(f<p))
# Rows of A are original tangent columns, not independent free variables.
A=np.zeros((r*(a+2*m),a*m*m),dtype=np.int64)
for t,(x,y,z) in enumerate((v[:a],v[a:a+m],v[a+m:]) for v in f):
    for i in range(a):
        for j in range(m):
            for k in range(m):
                s=(i*m+j)*m+k; b=t*(a+2*m)
                A[b+i,s]=y[j]*z[k]%p
                A[b+a+j,s]=x[i]*z[k]%p
                A[b+a+m+k,s]=x[i]*y[j]%p
B=A.copy(); labels=np.arange(len(B)); n=A.shape[1]; det=1
for k in range(n):
    ids=np.flatnonzero(B[k:,k])+k
    assert len(ids)>0
    j=int(ids[np.argmin(np.count_nonzero(B[ids,k:],axis=1))])
    B[[k,j]]=B[[j,k]]; labels[[k,j]]=labels[[j,k]]
    d=int(B[k,k]); det=det*d%p
    B[k,k:]=B[k,k:]*pow(d,-1,p)%p
    ids=np.flatnonzero(B[k+1:,k])+k+1
    B[ids,k:]=(B[ids,k:]-B[ids,k,None]*B[k,k:])%p
selected=labels[:n]
C=A[selected].copy()
for k in range(n):
    d=int(C[k,k]); assert d!=0
    ids=np.flatnonzero(C[k+1:,k])+k+1
    C[ids,k:]=(d*C[ids,k:]-C[ids,k,None]*C[k,k:])%p
assert not np.any(np.tril(C,-1))
assert det==1008
print('anchor',a,m,r,'rank',n,'det mod',p,det,'nonzero pivots',n,'zeros below',n*(n-1)//2)
