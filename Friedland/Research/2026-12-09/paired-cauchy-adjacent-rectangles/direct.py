"""Independent direct original-tangent controls for paired and odd-singleton assemblies."""
import numpy as np
from check import rank,row
import check as three
import check_four as four

def witness(a,g):
    C=three if a==3 else four
    b=2*g;c=b+a-1;r=a*g+1
    rng=np.random.default_rng(314159+a*100+g)
    X=np.zeros((r,a),dtype=np.int64);Y=np.zeros((r,b),dtype=np.int64);Z=np.zeros((r,c),dtype=np.int64)
    X[-1]=C.XM;Z[-1,:a-1]=C.ZM
    U=None
    for i in range(g):
        if i%2==0:
            U=rng.integers(1,101,(a,a),dtype=np.int64)
            V=U
            W=C.W if a==3 else C.WA
        else:
            V=C.M@U+rng.integers(1,101,(a,a),dtype=np.int64)
            W=C.W if a==3 else C.WB
        I=slice(a*i,a*(i+1));J=slice(2*i,2*(i+1));K=slice(a-1+2*i,a-1+2*(i+1))
        X[I]=V;Y[I,J]=C.Y;Y[-1,J]=C.YM
        Z[I,:a-1]=rng.integers(1,101,(a,a-1),dtype=np.int64);Z[I,K]=W
    return X,Y,Z

def direct(X,Y,Z):
    a,b,c=X.shape[1],Y.shape[1],Z.shape[1]
    E=np.eye(a,dtype=np.int64);B=np.eye(b,dtype=np.int64);C=np.eye(c,dtype=np.int64)
    L=[]
    for x,y,z in zip(X,Y,Z):
        L.extend(row(u,y,z) for u in E)
        L.extend(row(x,v,z) for v in B)
        L.extend(row(x,y,w) for w in C)
    return np.stack(L).T
if __name__=='__main__':
    for a in [3,4]:
        for g in [2,3,4,5,6,7,8]:
            M=direct(*witness(a,g));ranks=[rank(M,p) for p in [1009,1013]]
            print(a,2*g,2*g+a-1,M.shape,ranks,flush=True)
            assert max(ranks)==M.shape[0]
