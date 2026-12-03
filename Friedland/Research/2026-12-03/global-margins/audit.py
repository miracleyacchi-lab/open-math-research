"""Independent expansion of selected coefficients, plus the all-format audit."""
from functools import lru_cache
from pathlib import Path
import json, numpy as np
from verify import incidence,rank,determinant,sign_order

def direct_coefficient(w):
    shape=w['shape'];E,D=incidence(shape);N=len(E)
    rows=[(g,i) for g,R in enumerate(w['rows']) for i in R]
    offsets=[0,shape[0],shape[0]+shape[1]];d=sum(shape)
    target=tuple(x for M in w['margins'] for row in M for x in row)
    indices=[tuple(offsets[t]+e[t] for t in range(3)) for e in E]
    # Leibniz expansion in row order, signs determined by used-column mask.
    @lru_cache(None)
    def rec(mask,left):
        k=mask.bit_count()
        if k==N:return int(not any(left))
        g,i=rows[k];total=0
        for e in range(N):
            if mask>>e&1 or not D[i,e]:continue
            ii=[g*d+j for j in indices[e]]
            if not all(left[j]>0 for j in ii):continue
            ll=list(left)
            for j in ii:ll[j]-=1
            sign=(-1)**((mask>>(e+1)).bit_count())
            total+=sign*rec(mask|(1<<e),tuple(ll))
        return total
    v=rec(0,target)
    return v,rec.cache_info().currsize

if __name__=='__main__':
    W=json.loads(Path('coefficient_witnesses.json').read_text())
    for w in W:
        if np.prod(w['shape'])>12:continue
        v,states=direct_coefficient(w);assert v==w['coefficient'];print('DIRECT_LEIBNIZ',w['shape'],v,states,flush=True)
    for shape in [(2,2,2),(2,2,3)]:
        E,D=incidence(shape);N=len(E);d=len(D)
        for mask in range(1<<N):
            S=[j for j in range(N) if mask>>j&1];assert N*rank(D[:,S])>=d*len(S)
        print('DENSITY',shape,1<<N,flush=True)
    for k in range(2,10002):
        a=b=2*k;c=4*k-2;r=2*k*k;d=a+b+c-2;assert r*d==a*b*c and c<=(a-1)*(b-1)
        B=20*k*k-24*k+6
        # Bound the stronger prior threshold by its maximum over real t.
        assert 3*B>34*k*k-32*k+7
    print('HESSIAN_LIMIT_ARITHMETIC 10000',flush=True)
