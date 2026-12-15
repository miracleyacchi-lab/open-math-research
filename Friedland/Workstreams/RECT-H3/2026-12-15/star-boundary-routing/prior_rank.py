import numpy as np
from random import Random
def rank(A,P):
    A=np.array(A,dtype=np.int64,copy=True)%P
    r=0
    for j in range(A.shape[1]):
        ix=np.flatnonzero(A[r:,j])
        if not len(ix):continue
        i=r+int(ix[0]);A[[r,i]]=A[[i,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,P)%P
        if r+1<len(A):A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,None,j:])%P
        r+=1
        if r==A.shape[0]:break
    return r

def vectors(rng,d,P):return rng.integers(0,P,d).tolist()
def tangent_rows(ds,owners,partials):
    A,B,C=[np.eye(d,dtype=np.int64) for d in ds]
    def term(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()
    rows=[]
    for x,y,z in owners:
        rows.extend(term(v,y,z) for v in A)
        rows.extend(term(x,v,z) for v in B)
        rows.extend(term(x,y,v) for v in C)
    for y,z in partials[0]:rows.extend(term(v,y,z) for v in A)
    for x,z in partials[1]:rows.extend(term(x,v,z) for v in B)
    for x,y in partials[2]:rows.extend(term(x,y,v) for v in C)
    return rows

def make_case(ds,m,counts,prime,seed):
    rng=np.random.default_rng(seed)
    a,b,c=ds
    owners=[[vectors(rng,d,prime) for d in ds] for i in range(m)]
    parts=[[[vectors(rng,ds[j],prime) for j in range(3) if j!=i] for _ in range(counts[i])] for i in range(3)]
    return dict(ds=ds,owners=owners,partials=parts,P=prime)

