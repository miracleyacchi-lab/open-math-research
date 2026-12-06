"""Independent shared-radial block Gale checks; no use of the indicator graph chart."""
from verify import rank,null,stack_maps
from math import gcd
import numpy as np
from collections import Counter
for p in (1009,1013):
    rng=np.random.default_rng(2026120624+p);C=Counter()
    for u,v,n,r in [(5,36,91,126),(5,42,105,147),(5,46,112,160),(6,36,120,162)]:
        S=u+v-2;D=u*v-r;d=D-S;t=r-n;g=gcd(D,d);L,K=D//g,d//g
        assert r*d==t*D and r%L==0 and r//L==t//K
        X=rng.integers(0,p,(r,u));Y=rng.integers(0,p,(r,v));H=null(np.einsum('ri,rj->rij',X,Y).reshape(r,u*v),p).T.reshape(-1,u,v)
        assert len(H)==D
        Ks=[]
        for i in range(r):
            B=null(np.vstack([(H@Y[i]).T,(X[i]@H).T])%p,p);assert B.shape[1]==d;Ks.append(B)
        total=0
        for s in range(0,r,L):
            G=rng.integers(0,p,(K,L));assert rank(G,p)==K
            rho=rank(stack_maps(Ks[s:s+L],G,p),p);assert rho==L*d==K*D
            total+=rho;C['blocks']+=1
        assert total==r*d
        C['formats']+=1
        print('global shared radial',p,(u,v,n),r,'ratio',L,K,'rank',total,'/',r*d,flush=True)
    print('total',p,dict(C),flush=True)
