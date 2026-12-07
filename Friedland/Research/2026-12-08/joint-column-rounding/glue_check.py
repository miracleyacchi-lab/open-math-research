"""Original-format actual shared-factor check for v=2,l=1: (6,12,20;r=40)."""
import numpy as np
from verify import rank
for p in (1009,1013):
    rng=np.random.default_rng(p+20261208);g,d,b,c,t=4,3,6,20,10;r=g*t
    X=rng.integers(0,p,(r,d));Y=rng.integers(0,p,(r,b));Z=rng.integers(0,p,(r,c))
    ea,eb,ec=(np.eye(n,dtype=np.int64) for n in (d,b,c));ranks=[]
    for i in range(g):
        cols=[]
        for j,(x,y,z) in enumerate(zip(X,Y,Z)):
            cols.extend(np.einsum('a,b,c->abc',v,y,z).reshape(-1) for v in ea)
            if j//t==i:
                cols.extend(np.einsum('a,b,c->abc',x,v,z).reshape(-1) for v in eb)
                cols.extend(np.einsum('a,b,c->abc',x,y,v).reshape(-1) for v in ec)
        rr=rank(np.array(cols),p);assert rr==d*b*c;ranks.append(rr)
    print('PASS same actual tuple',p,ranks,'global rank by direct sum',sum(ranks),flush=True)
