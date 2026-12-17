#!/usr/bin/env python3
"""Independent echelon check of the stored row/column minors (no recorded
pivot inverses and no use of check_no_carry.eliminate)."""
import json, sys
import numpy as np

def upper(A,p):
    A=A.copy() % p
    for k in range(A.shape[0]):
        nz=np.flatnonzero(A[k:,k])
        assert len(nz)>0, ('singular recorded minor',k)
        i=k+int(nz[0]); A[[i,k]]=A[[k,i]]
        inv=pow(int(A[k,k]),-1,p)
        fac=A[k+1:,k]*inv%p
        A[k+1:,k:]=(A[k+1:,k:]-fac[:,None]*A[k,k:])%p
    return A

def solve(A,T,p):
    # Substitute all right sides together after forward elimination.
    M=np.concatenate((A,T),axis=1)
    n=A.shape[0]; U=upper(M,p)
    V=np.zeros_like(T)
    for k in range(n-1,-1,-1):
        V[k]=(U[k,n:]-U[k,k+1:n]@V[k+1:])*pow(int(U[k,k]),-1,p)%p
    assert not np.any((A@V-T)%p)
    return V

def basis(M,row,col,p):
    assert len(set(row))==len(row)==len(col)==len(set(col))
    free=sorted(set(range(M.shape[1]))-set(col))
    V=np.zeros((M.shape[1],len(free)),dtype=np.int64)
    V[free]=np.eye(len(free),dtype=np.int64)
    V[col]=solve(M[np.ix_(row,col)],-M[np.ix_(row,free)],p)
    assert not np.any(M@V%p)
    return V

d=json.load(open(sys.argv[1])); p,a,b,c,r=(d[k] for k in ['field','a','b','c','r'])
seq=[]; s=d['seed']
for _ in range(r*(a+b)):
    s=(1664525*s+1013904223)&0xffffffff;seq.append(s%p)
X=np.array(seq[:a*r],dtype=np.int64).reshape(r,a); Y=np.array(seq[a*r:],dtype=np.int64).reshape(r,b)
R=(X[:,:,None]*Y[:,None,:]).reshape(r,a*b)%p
W=basis(R,d['radial']['rows'],d['radial']['columns'],p)
def contract(T,x,y):
    U=T.reshape(a,b,-1)
    return np.concatenate((np.sum(U*y[None,:,None],axis=1),np.sum(U*x[:,None,None],axis=0)),axis=0)%p
K=[]
for k,z in enumerate(d['slices']):
    P=contract(W,X[k],Y[k])
    K.append(W@basis(P,z['rows'],z['columns'],p)%p)
assert len(K)==c
for j,z in enumerate(d['blocks']):
    assert z['owner']==j
    ks=[k for k in range(c) if k*d['f']<(j+1)*d['l'] and j*d['l']<(k+1)*d['f']]
    assert ks==z['slices']
    M=contract(np.concatenate([K[k] for k in ks],axis=1),X[c+j],Y[c+j])
    assert z['columns']==list(range(M.shape[1]))
    upper(M[z['rows']],p)
print('PASS independent selected minors: 1 radial,',len(K),'slice,',len(d['blocks']),'contraction')
