import node2
import numpy as np
# Free y directions, rather than the quadratic template, for general-a pairs.
base = node2.make
def free(a,s,n,p):
    h,d,X,Y,W,V,T,XM,ZM,YM = base(a,s,n,p)
    rng = np.random.default_rng(87654321+a)
    Y = np.stack([np.ones(a,dtype=np.int64), rng.choice(np.arange(1,500), size=a, replace=False)],axis=-1)
    return h,d,X,Y,W,V,T,XM,ZM,YM
node2.make=free
for a in range(3,21):
    q=[node2.check(a,a-1,2,p) for p in (1009,1013)]
    print(a,q,flush=True)
