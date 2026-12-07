#!/usr/bin/env python3
"""Exact controls of original central tangent matrices, including dependent first factors and defective cores.
The arbitrary-dimensional theorem is proved separately, not by these controls.
"""
from pathlib import Path
import json
import numpy as np
from verify_compressed_literal import rref, PRIME

HERE=Path(__file__).resolve().parent

def case(nu,a,gamma,seed,expected):
    h=(a+nu-2)//2
    p,b=a-gamma,h-gamma
    k=(nu*a+gamma)//4
    rng=np.random.default_rng(seed)
    x=rng.integers(1,101,(k,p),dtype=np.int64)
    y=rng.integers(1,101,(k,b),dtype=np.int64)
    z=rng.integers(1,101,(k,b),dtype=np.int64)
    mat=np.zeros((p*b*b,k*(p+2*b)),dtype=np.int64)
    col=0
    for i in range(k):
        for j in range(p):
            mat[j*b*b:(j+1)*b*b,col]=np.outer(y[i],z[i]).ravel()
            col+=1
        for j in range(b):
            tensor=np.zeros((p,b,b),dtype=np.int64)
            tensor[:,j,:]=np.outer(x[i],z[i])
            mat[:,col]=tensor.ravel(); col+=1
        for j in range(b):
            tensor=np.zeros((p,b,b),dtype=np.int64)
            tensor[:,:,j]=np.outer(x[i],y[i])
            mat[:,col]=tensor.ravel(); col+=1
    rank=len(rref(mat,mat.shape[1])[1])
    assert rank==expected,(a,gamma,rank,expected)
    pairs=[]
    for u,v in [(y,z),(x,z),(x,y)]:
        products=np.array([np.outer(u[i],v[i]).ravel() for i in range(k)]).T
        pairs.append(len(rref(products,k)[1]))
    assert pairs==[k,k,k]
    first_rank=len(rref(x.T,k)[1])
    assert first_rank==min(p,k)
    return dict(nu=nu,a=a,gamma=gamma,h=h,p=p,b=b,k=k,seed=seed,prime=PRIME,
                actual_central_rank=rank,checked_central_rank=expected,dimension_count_central_rank=min(p*b*b,k*(p+2*b-2)),
                pair_product_ranks=pairs,first_rank=first_rank,
                full_ambient_rank_by_exact_sector_identity=rank+3*gamma*k,
                full_expected_rank=k*(a+2*h-2),
                factors=dict(x=x.tolist(),y=y.tolist(),z=z.tolist()))

def main():
    results=[]
    for args in [(3,21,5,20261208,442),(3,35,11,20261209,1044),
                 (3,17,5,20261210,192),(1,21,7,20261211,112),
                 (3,23,7,20261212,400)]:
        results.append(case(*args))
        print('CORE_PASS',args,results[-1]['actual_central_rank'],flush=True)
    output=dict(status='PASS',finite_controls_only=True,formal_lean_checked=False,
                cases=results,scope='Original central tangent columns and actual pair products; the exact tensor-sector identity lifts the displayed ranks.')
    (HERE/'DEPENDENT_CORE_CHECKS.json').write_text(json.dumps(output,indent=2)+'\n')

if __name__=='__main__':
    main()
