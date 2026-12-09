#!/usr/bin/env python3
"""Generate exhaustive interval proof and verify every rational dual.
Floating-point LP only proposes branches and multipliers. Any failure aborts.
No finite search over exponent or prime values.
"""
from fractions import Fraction as F
from math import sqrt
import json
import time
import numpy as np
from scipy.optimize import linprog


def fib(n):
    a,b=0,1
    for _ in range(n):
        a,b=b,a+b
    return a


def prove(n):
    target=fib(n+2)-1
    size=3*n-1
    E=np.eye(size,dtype=int)
    H,M,D=E[:n],E[n:2*n-1],E[2*n-1:]
    zero=np.zeros(size,dtype=int)
    base=[(H[i]+D[i]+(M[i] if i<n-1 else 0)-sum(H[:i],zero),1)
          for i in range(n)]
    blocks=[(i,j) for i in range(n-1) for j in range(i+1,n)]
    terms={(i,j):(D[i],sum(M[i:j],zero)+D[j]) for i,j in blocks}
    obj=sum(H)
    cnt=leaves=duals=maxdepth=0
    def go(rows,depth=0):
        nonlocal cnt,leaves,duals,maxdepth
        cnt+=1
        maxdepth=max(depth,maxdepth)
        A=np.array([i for i,j in rows])
        b=np.array([j for i,j in rows])
        o=linprog(-obj,A_ub=A,b_ub=b,bounds=(0,None),method='highs')
        assert o.success
        if -o.fun<=target+1e-8:
            lam=[F(float(-x)).limit_denominator(10**6) for x in o.ineqlin.marginals]
            assert all(x>=0 for x in lam)
            assert sum(x*int(y) for x,y in zip(lam,b))<=target
            assert all(sum(x*int(y) for x,y in zip(lam,A[:,j]))>=obj[j] for j in range(size))
            leaves+=1
            duals+=sum(bool(x) for x in lam)
            return
        x=o.x
        violations=[]
        for i,j in blocks:
            v=min(H[k]@x for k in range(i,j))-max(t@x for t in terms[i,j])
            if v>1e-8:
                violations.append((v,i,j))
        assert violations, ('uncertified candidate',n,-o.fun,x)
        _,i,j=max(violations,key=lambda t:t[0]/(t[2]-t[1])**.5)
        for k in range(i,j):
            for t in terms[i,j]:
                go(rows+[(H[k]-t,0)],depth+1)
    go(base)
    return dict(n=n,factor=target+1,nodes=cnt,leaves=leaves,dual_nonzero=duals,max_depth=maxdepth)


if __name__=='__main__':
    from sys import argv
    lengths=list(map(int,argv[1:])) if len(argv)>1 else list(range(1,10))
    assert all(1<=n<=9 for n in lengths)
    for n in lengths:
        print(json.dumps(prove(n),sort_keys=True),flush=True)
