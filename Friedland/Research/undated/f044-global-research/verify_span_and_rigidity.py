#!/usr/bin/env python3
"""Independent generic-span and differential Gale checks, exact GF(p)."""
import numpy as np
from itertools import combinations
from verify_F044 import rank,null,constraints,rref

def generic_spaces(a,b,r,p,seed):
    rng=np.random.default_rng(seed);d=a*b-r;q=(a-1)*(b-1)+1-r
    for attempt in range(1,30):
        X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
        S=(X[:,:,None]*Y[:,None,:]).reshape(r,a*b)%p
        V=null(S,p)
        if V.shape[1]!=d:continue
        # coordinates of all N_i in V, not just a separate matrix space
        Ns=[null(constraints(X,Y,i,p)[:-1]@V%p,p) for i in range(r)]
        if all(N.shape[1]==q for N in Ns):return V,Ns,attempt
    raise AssertionError(('generic locus not obtained',a,b,r,p))

def span_test(a,b,r,p,seed):
    d=a*b-r;V,Ns,attempt=generic_spaces(a,b,r,p,seed)
    assert rank(np.column_stack(Ns),p)==d
    T=(a-2)*(b-2)+2;g=a+b-1
    size=3 if r<=T else g
    assert size<=r
    checks=0
    for I in [tuple(range(size)),tuple(range(r-size,r))]:
        assert rank(np.column_stack([Ns[i] for i in I]),p)==d;checks+=1
    print(f'GENERIC_SUM {a}x{b} r={r} p={p} d={d} q={Ns[0].shape[1]} group={size} checks={checks} attempt={attempt}',flush=True)

def rigidity_test(a,b,c,r,p,seed):
    V,Ns,attempt=generic_spaces(a,b,r,p,seed);d=V.shape[1];h=r-c;q=Ns[0].shape[1];rng=np.random.default_rng(seed+9)
    G=rng.integers(0,p,(h,r),dtype=np.int64)
    Phi=np.column_stack([np.kron(G[:,i,None],Ns[i]) for i in range(r)])%p
    K=null(Phi,p);L=null(Phi.T,p);W=[];projs=[]
    for i in range(r):
        M=Ns[i]@K[i*q:(i+1)*q,:]%p;W.append(M);projs.append(rank(M,p))
        for j in range(h):assert not np.any(L[j*d:(j+1)*d,:].T@M%p)
    w=rank(np.column_stack(W),p)
    assert h*w<=rank(Phi,p)
    print(f'GALE_RIGIDITY {a}x{b}x{c} r={r} p={p} rank={rank(Phi,p)} kernel={K.shape[1]} cokernel={L.shape[1]} W={w}/{d} projection_dims={projs}',flush=True)

if __name__=='__main__':
    cases=[(4,4,r) for r in (3,4,6,7,9)]+[(4,7,r) for r in (4,7,9,10,12,18)]+[(5,5,r) for r in (3,7,8,9,16)]+[(5,6,r) for r in (6,9,10,15,20)]+[(6,8,r) for r in (8,17,25,35)]
    for p in (1009,1013):
        for i,case in enumerate(cases):span_test(*case,p,44300+i)
        rigidity_test(3,3,3,4,p,44500)
        rigidity_test(3,5,5,7,p,44501)
    print('ALL_50_GENERIC_SUM_AND_4_RIGIDITY_CHECKS_PASSED')
