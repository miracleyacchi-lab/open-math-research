"""Extra independent genuine q=1 grouped residual checks, beyond u=3."""
import numpy as np
from check import grouped
for p in (10007,10009):
    rng=np.random.default_rng(20261208+p)
    for u,v,n,r,t,d,l in [(5,13,39,47,8,2,6),(5,17,51,62,11,3,6),(5,22,67,81,14,4,6),(6,15,59,69,10,2,7)]:
        S=u+v-2
        assert (n*u*v+n+S-1)//(n+S)==r
        assert r==n+t and d==u*v-r-S and l==(n+t-1)//t+1 and l>u and (l-1)*d<=v-2
        X=rng.integers(0,p,(r,v),dtype=np.int64);Y=rng.integers(0,p,(r,u),dtype=np.int64)
        a,b=grouped(n,u,v,X,Y,p)
        assert a==b==n*d
        print('actual grouped',p,(u,v,n),r,d,a,b,flush=True)
