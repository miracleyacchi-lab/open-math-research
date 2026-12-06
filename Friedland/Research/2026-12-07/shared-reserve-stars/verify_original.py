"""Independent literal tangent rank for the smallest nonuniform example."""
from random import Random
import numpy as np
from verify import rank
from verify_star import examples

a,b,c,r,m,T,sol,x,H=next(z for z in examples() if z[:3]==(8,8,17))
for p in (1009,1013):
    rng=Random(612071+p)
    def rand(n):return np.array([rng.randrange(p) for _ in range(n)],dtype=np.int64)
    rows=[]
    for g,mg in enumerate(m):
        for i in range(mg):
            u=rand(a);z=rand(c);v=np.zeros(b,dtype=np.int64);v[g]=1
            for j in T[g]:
                # actual factor scaling: inverse weight 2 on unselected edges
                v[j]=rng.randrange(p)*(1 if g in sol and j in sol[g][0] else pow(2,-1,p))%p
            for j in range(a):
                M=np.zeros((a,b,c),dtype=np.int64);M[j,:,:]=np.outer(v,z)%p;rows.append(M.ravel())
            for j in range(b):
                M=np.zeros((a,b,c),dtype=np.int64);M[:,j,:]=np.outer(u,z)%p;rows.append(M.ravel())
            for j in range(c):
                M=np.zeros((a,b,c),dtype=np.int64);M[:,:,j]=np.outer(u,v)%p;rows.append(M.ravel())
    R=rank(rows,p);assert R==a*b*c
    print(f'original tangent {a}x{b}x{c} r={r} GF{p} rank={R}/{a*b*c}',flush=True)
