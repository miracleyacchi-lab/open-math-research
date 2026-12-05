from pathlib import Path
from itertools import product
import json
# Reuse definitions only. The earlier exhaustive audit is not rerun here.
exec(Path(__file__).with_name('audit.py').read_text().split('C=dict(')[0])
@lru_cache(None)
def prunings(t):
    p,m,ch=t
    res=[]
    for opts in product(*[(None,)+prunings(c) for c in ch]):
        cs=tuple(c for c in opts if c is not None)
        res.append((p,(p+1)//prod(c[0] for c in cs),cs))
    return tuple(res)
C=dict(trees=0,prunings=0,pruned_improves_full_and_path=0,selected_residue_checks=0,exact_pruned_resultants=0)
examples=[]
for p0 in sp.primerange(3,2500):
    p=int(p0)
    if p==5:continue
    try:t=tree(p)
    except ValueError:continue
    ps=[v[0] for v in nodes(t)]
    if len(ps)!=len(set(ps)) or prod(v+1 for v in ps)>=2*prod(ps):continue
    C['trees']+=1
    opts=prunings(t);C['prunings']+=len(opts)
    b=min(opts,key=lambda u:(branch_cost(u),size(u)))
    cost=branch_cost(b)
    assert cost<=branch_cost(t)
    if cost<min(branch_cost(t),path_cost(t)):
        C['pruned_improves_full_and_path']+=1
        if len(examples)<10:examples.append(dict(p=p,cost=cost,full=branch_cost(t),path=path_cost(t),selected=repr(b)))
    w=dict(weights(t));subw=dict(weights(b))
    assert all(w[p]==v for p,v in subw.items())
    for r in (0,1,p//2,p-1):
        k=nonnegative_repr(b,r)
        assert sum(w[u]*v for u,v in k.items())%p==r
        C['selected_residue_checks']+=1
    for beta in (2,5):
        if p==beta:continue
        order=int(sp.n_order(beta,p))
        if order%2:continue
        n=order//2
        if pow(beta,n,p*p)==p*p-1:continue
        q=cost
        while gcd(q,n*p)!=1:q+=1
        if q>32:continue
        k0=liftmarks(b,beta,n,q,2)
        k={u:k0.get(u,0) for u in ps}
        P=poly(t,k);T=sp.Poly(z**q+beta**n,z)
        R=int(sp.resultant(T,P));assert R and R%p**2==0
        C['exact_pruned_resultants']+=1
print(json.dumps(dict(counts=C,examples=examples),sort_keys=True,indent=2))
