"""Rational identity test: fixed 4x4x6 Fourier start has zero first lift."""
from verify_F050 import incidence
import sympy as s
import numpy as np
sets=[[4,1,2,7],[3,2,6,1],[3,1,0,4,5,2]];r=8
E,B=incidence(sets,r);BB=[s.Matrix(x.tolist()) for x in B];K=[M.nullspace() for M in BB];L=[M.T.nullspace() for M in BB];checked=0
for rho in range(r):
    for sig in range(r):
        for v in K[sig]:
            H=BB[sig]*s.diag(*list(v))*BB[sig].T
            for w in L[rho]:
                assert w.T*H==s.zeros(1,sum(map(len,sets)))
                checked+=1
print('EXACT_RATIONAL_ZERO_FIRST_ORDER', 'deficit',sum(map(len,K)),'left_dim',sum(map(len,L)),'Hessian_pairings',checked,flush=True)
