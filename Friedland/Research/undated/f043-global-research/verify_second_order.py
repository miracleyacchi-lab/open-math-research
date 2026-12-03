#!/usr/bin/env python3
"""Exact second-order Schur complement certificates in odd prime fields."""
import numpy as np
from verify_F043 import jac,rank,rref,null,support,cd

def inverse(A,p):
    n=A.shape[0];B,piv=rref(np.column_stack((A,np.eye(n,dtype=np.int64))),p)
    assert piv==list(range(n));I=B[:,n:]
    assert np.array_equal(A@I%p,np.eye(n,dtype=np.int64));return I

def check(abc,p=101,seed=43000):
    a,b,c=abc;N=a*b*c;r=cd(N,a+b+c-2)
    S=support(a,b,r)
    factors=[np.eye(a,dtype=np.int64)[[i for i,j in S]],np.eye(b,dtype=np.int64)[[j for i,j in S]],np.array([[pow(t+1,k,p) for k in range(c)] for t in range(r)],np.int64)]
    rng=np.random.default_rng(seed);directions=[rng.integers(0,p,A.shape,dtype=np.int64) for A in factors]
    J0=jac(*factors,p);Jplus=jac(*[(A+B)%p for A,B in zip(factors,directions)],p);Jminus=jac(*[(A-B)%p for A,B in zip(factors,directions)],p)
    J1=(Jplus-Jminus)*pow(2,-1,p)%p;J2=(Jplus+Jminus-2*J0)*pow(2,-1,p)%p
    # Verify the exact coefficient expansion at a third parameter.
    assert np.array_equal(jac(*[(A+3*B)%p for A,B in zip(factors,directions)],p),(J0+3*J1+9*J2)%p)
    K=null(J0,p);L=null(J0.T,p);R=N-L.shape[1]
    C=rref(J0,p,False)[1];P=rref(J0[:,C].T,p,False)[1]
    assert len(C)==len(P)==R
    D1=L.T@J1@K%p;first=rank(D1,p)
    if first==L.shape[1]:
        print(f'SECOND_ORDER_NOT_NEEDED {abc} p={p} R={R} first={first} N={N}',flush=True);return
    A0=J0[np.ix_(P,C)];Ainv=inverse(A0,p)
    S2=(L.T@J2@K - (L.T@J1[:,C]%p)@Ainv@(J1[P,:]@K%p))%p
    L1=null(D1.T,p);K1=null(D1,p);second=rank(L1.T@S2@K1%p,p)
    lower=R+first+second;rr=rank(Jplus,p)
    assert rr>=lower
    print(f'SCHUR_LIFT {abc} p={p} r={r} R={R} first={first} second={second} bound={lower} actual={rr} N={N}',flush=True)

if __name__=='__main__':
    for p in (101,103):
        for i,abc in enumerate(((3,5,5),(5,8,20),(5,9,21),(5,10,25))):
            check(abc,p,43001+i)
