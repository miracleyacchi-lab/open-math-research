#!/usr/bin/env python3
"""Exact consecutive-column witnesses for actual a=13 Schur family."""
from pathlib import Path
import json, hashlib
import numpy as np
import local_schur as s

HERE=Path(__file__).resolve().parent

def run():
    a,h,k,p=13,6,4,1009
    marks=[(np.eye(a,dtype=np.int64)[l],np.eye(h,dtype=np.int64)[l],np.eye(h,dtype=np.int64)[l]) for l in range(k)]
    core=np.array([r for f in marks for r in s.literal_rows(*f,a,h,True,range(h))],dtype=np.int64)%p
    K,free,cpiv=s.kernel(core,p)
    assert K.shape==(468,376) and len(cpiv)==92
    assert np.array_equal(K,np.eye(468,dtype=np.int64)[:,free])
    rng=np.random.default_rng(2026120722013)
    groups=[list(range(j,min(j+3,len(free)))) for j in range(0,len(free),3)]
    accepted={};blocks=[]
    for trial in range(8):
        X,draws=s.invertible(a,p,rng)
        B=dict(first_basis=X.tolist(),first_basis_draws=draws,
               t=rng.choice(np.arange(1,p),size=a,replace=False).tolist(),
               s=rng.choice(np.arange(1,p),size=a,replace=False).tolist(),
               y_tails=rng.integers(0,p,(a,h)).tolist(),
               z_tails=rng.integers(0,p,(a,h)).tolist())
        data,R=s.reduce_block(a,h,p,marks,K,B)
        assert R.shape==(3,376)
        B.update({key:data[key] for key in ('border_dimension','border_rank','literal_matrix_shape','literal_matrix_sha256','restricted_matrix_shape','restricted_matrix_sha256','schur_rows','schur_pivots')})
        blocks.append(B)
        for j,g in enumerate(groups):
            if j in accepted:continue
            if len(s.rref(R[:,g],p)[1])==len(g):
                accepted[j]=trial
        print('BLOCK',trial,'border_rank',data['border_rank'],'groups_certified',len(accepted),'of',len(groups),flush=True)
        if len(accepted)==len(groups):break
    assert len(accepted)==126
    out=dict(a=a,h=h,k=k,p=p,nu=1,gamma=3,D=376,q=126,m=258,r=1642,slack=2,
             seed=2026120722013,marks=[[v.tolist() for v in f] for f in marks],
             core_free_columns=free,core_rank=len(cpiv),
             groups=groups,group_witnesses=accepted,blocks=blocks,
             additive_weights=free)
    raw=s.canonical(out)
    path=HERE/'torus13_certificate.json';path.write_text(raw)
    print('ALL_126_GROUPS_CERTIFIED',len(blocks),'sha256',hashlib.sha256(raw.encode()).hexdigest(),flush=True)

if __name__=='__main__':run()
