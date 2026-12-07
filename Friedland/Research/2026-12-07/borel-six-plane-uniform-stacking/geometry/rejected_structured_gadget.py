#!/usr/bin/env python3
"""Reproduce the rejected I+J nu3 first-factor choice; no defect claim."""
import random
import sympy as S
from verify_uniform_gadgets import reconstructed

for trial in range(20):
    rng=random.Random(202612073300+trial);k=12
    U=S.eye(k)+S.ones(k,k)
    V=S.Matrix([[rng.randint(-2,2) for j in range(3)] for i in range(k)])
    X=U.col_join(V.T*U)
    C=dict(a0=15,k0=12,nu=3,nodes=list(range(1,16)),X=[[int(v) for v in r] for r in X.tolist()],
           Y=[[1,rng.randint(1,7)] for _ in range(k)],Z=[[1,rng.randint(1,7)] for _ in range(k)])
    H,Q=reconstructed(C)
    left_dimension=len(S.Matrix(H).T.nullspace())
    assert left_dimension==7
    print('REJECTED_STRUCTURED_NU3',trial,'seed',202612073300+trial,'H_rank',48-left_dimension,'required',45,flush=True)
print('ALL_20_STRUCTURED_CHOICES_REJECTED_NO_GENERIC_DEFECT_CLAIM')
