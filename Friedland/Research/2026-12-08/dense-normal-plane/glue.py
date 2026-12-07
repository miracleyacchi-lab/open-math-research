"""One common actual tuple for the perfect format (24,5,33), r=66."""
import numpy as np
from prior import rank

def run(p):
    d,b,c,g,t=4,5,33,6,11
    r=g*t;rng=np.random.default_rng(8812+p)
    Y=rng.integers(0,p,(r,b));Z=rng.integers(0,p,(r,c));X=rng.integers(0,p,(r,d))
    A=np.eye(d,dtype=np.int64);B=np.eye(b,dtype=np.int64);C=np.eye(c,dtype=np.int64)
    total=0
    for j in range(g):
        cols=[]
        for i,(x,y,z) in enumerate(zip(X,Y,Z)):
            cols.extend(np.einsum('a,b,c->abc',v,y,z).reshape(-1) for v in A)
            if j*t<=i<(j+1)*t:
                cols.extend(np.einsum('a,b,c->abc',x,v,z).reshape(-1) for v in B)
                cols.extend(np.einsum('a,b,c->abc',x,y,v).reshape(-1) for v in C)
        got=rank(np.array(cols),p);assert got==d*b*c,(p,j,got);total+=got
        print('PASS',p,'group',j,'rank',got,flush=True)
    assert total==d*g*b*c
    print('PASS',p,'shared tuple direct sum',total,flush=True)
for p in [1009,1013]:run(p)
