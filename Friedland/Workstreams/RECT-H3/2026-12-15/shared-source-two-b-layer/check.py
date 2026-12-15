"""Separate exact finite replay of actual, cyclically perturbed tangent matrices."""
import json
from math import ceil
from fractions import Fraction
import numpy as np
P=1009
def rank(M):
    M=np.array(M,dtype=np.int64,copy=True)
    k=0
    for j in range(M.shape[1]):
        inds=np.flatnonzero(M[k:,j])
        if len(inds)==0: continue
        i=k+int(inds[0])
        M[[k,i]]=M[[i,k]]
        M[k,j:]=M[k,j:]*pow(int(M[k,j]),-1,P)%P
        M[k+1:,j:]=(M[k+1:,j:]-M[k+1:,j,None]*M[k,j:])%P
        k+=1
        if k==M.shape[0]:break
    return k

def witness(a,b,c,E,epsilon,seed):
    n=a-2
    grps=[n+(E==2*b-1 and j==0) for j in range(b)]
    rng=np.random.default_rng(seed)
    A=np.eye(a,dtype=np.int64)
    B=np.eye(b,dtype=np.int64)
    C=np.eye(c,dtype=np.int64)
    def ten(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()
    cols=[]
    for j,size in enumerate(grps):
        for u in range(size):
            z=rng.integers(0,P,c,dtype=np.int64)
            x=rng.integers(0,P,a,dtype=np.int64)
            y=B[j].copy()
            if u<n-1:
                k=(j+u+1)%b
                if E==2*b or k!=0: y[k]=epsilon
            cols.extend(ten(t,y,z) for t in A)
            cols.extend(ten(x,t,z) for t in B)
            cols.extend(ten(x,y,t) for t in C)
    return rank(np.array(cols).T%P)

cases=[]
for a in range(4,7):
    for b in range(a,min(9,a+3)):
        n=a-2
        L=a+b-2
        for E in (2*b-1,2*b):
            if E==2*b-1 and n*L%2==0: continue
            r=a*b-E
            good=[c for c in range(b+1,(a-1)*(b-1)) if ceil(Fraction(a*b*c,L+c))==r and 2*c<=r+n*n]
            if good:
                c=max(good)
                seed=20261215+a*10000+b*100+c
                eps=7
                k=witness(a,b,c,E,eps,seed)
                assert k==a*b*c,(a,b,c,E,k)
                cases.append(dict(a=a,b=b,c=c,E=E,epsilon=eps,seed=seed,rank=k))
print(json.dumps(dict(status="PASS",prime=P,count=len(cases),sum_rank=sum(o['rank'] for o in cases),cases=cases),indent=2))
