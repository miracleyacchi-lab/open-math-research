#!/usr/bin/env python3
"""Exact finite regressions for the overmarked local rank formula.
Uses the original 3-factor Jacobian, not the compressed formula for rank.
"""
from friedland_F040_verify import jac,rank
import numpy as np

def expected(a,B,n,m,R):
    d=max(0,a*n-m);q=R-m;p=B-m
    return a*B*n-max(0,d*p-min(n,d)*q)

def check(a,B,n,m,R,p):
    assert a>=n+1 and m>=(a-1)*(n-1)+1 and B>=m and R>=m
    target=expected(a,B,n,m,R)
    for attempt in range(1,6):
        rng=np.random.default_rng(1202040+10000*a+100*m+R+attempt)
        X=rng.integers(0,p,(R,a),dtype=np.int64);Y=rng.integers(0,p,(R,B),dtype=np.int64);Z=np.zeros((R,n),dtype=np.int64)
        Y[:m]=np.eye(B,dtype=np.int64)[:m];Z[:m]=rng.integers(0,p,(m,n),dtype=np.int64)
        J=jac(X,Y,Z,p);r=rank(J,p);assert r<=target,(a,B,n,m,R,p,r,target)
        if r==target:break
    else:raise AssertionError((a,B,n,m,R,p,r,target))
    return f'OVERMARK {a}x{B}x{n} m={m} R={R} p={p} rank={r}/{a*B*n} attempt={attempt}'

if __name__=='__main__':
    count=0
    for p in [1009,1013]:
        for a,n in [(4,3),(5,3),(6,4)]:
            m0=(a-1)*(n-1)+1
            for m in range(m0,a*n+1):
                for q in [0,1,3]:
                    print(check(a,m+2,n,m,m+q,p),flush=True);count+=1
        for L in [2,3,5]:
            print(check(5,6*L+6,3,10,10*L,p),flush=True);count+=1
    print('OVERMARK_ALL_CHECKS',count,flush=True)
