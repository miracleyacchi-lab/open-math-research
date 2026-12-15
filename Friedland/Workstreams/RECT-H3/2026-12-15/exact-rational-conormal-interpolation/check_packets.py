"""Independent row-packet check: literal projected rank-one evaluations, mod a prime.
No numerical rank tolerance, no external data, no repository or network writes.
"""
import numpy as np
from collections import Counter
from math import ceil
P=1009
rng=np.random.default_rng(202612150931)

def null(A):
    A=A.copy()%P
    m,n=A.shape
    piv=[]
    for j in range(n):
        i=len(piv)
        at=np.flatnonzero(A[i:,j])
        if not len(at):continue
        A[[i,i+at[0]]]=A[[i+at[0],i]]
        A[i]=A[i]*pow(int(A[i,j]),-1,P)%P
        rows=np.flatnonzero(A[:,j]);rows=rows[rows!=i]
        A[rows]=(A[rows]-A[rows,j,None]*A[i])%P
        piv.append(j)
        if len(piv)==m:break
    free=sorted(set(range(n))-set(piv))
    W=np.zeros((n,len(free)),dtype=np.int64)
    W[free]=np.eye(len(free),dtype=np.int64)
    if piv:W[piv]=-A[:len(piv),free]%P
    return W

def packet(h,K,m,n,g):
    cells=[(i,j) for i in range(m) for j in range(n) if not (i==j and i<g)]
    N=len(cells); L=m+n-2; T=g*(n-2)+K*m
    assert T==h*L and N>=L
    lambdas=np.array([[pow(t,p,P) for p in range(h)] for t in range(1,K+1)],dtype=np.int64)
    I,J=np.array(cells).T
    for attempt in range(1,7):
        X=rng.integers(0,P,size=(N-L,m));Y=rng.integers(0,P,size=(N-L,n))
        W=null(X[:,I]*Y[:,J]%P)
        if W.shape[1]!=L:continue
        # For the surviving G=W@C, C of shape (L,h), impose all row/column labels.
        rows=[np.outer(w,lambdas[q]).ravel()%P
              for w,(i,j) in zip(W,cells)
              for q in ([i] if i<g else [])+([j] if j<K else [])]
        M=np.array(rows)
        assert M.shape==(h*L,h*L)
        if null(M).shape[1]==0:return attempt,h*L
    raise AssertionError((h,K,m,n,g))

def layout(h,K):
    u=(K-3)//(K-h)+1
    cap=u*h//(u+1)
    t=(K+cap-1)//cap
    ns=2+u*(K-h)
    gs=[cap]*(t-1)+[K-(t-1)*cap]
    ms=[u*(h-g) for g in gs]
    assert sum(gs)==K and ns>=K and all(m>=g>=1 for m,g in zip(ms,gs))
    assert sum(m+ns-2 for m in ms)*h==K*(sum(ms)+ns-2)
    return ns,ms,gs

counts=Counter();largest=0;cases=0
for h in range(2,10):
    for K in range(h+1,3*h+1):
        n,ms,gs=layout(h,K)
        cases+=1
        for m,g in sorted(set(zip(ms,gs))):
            attempt,size=packet(h,K,m,n,g)
            counts[attempt]+=1;largest=max(largest,size)
print('layouts',cases,'distinct packet cases',sum(counts.values()),'successful attempt numbers',sorted(counts.items()),'max square order',largest)
