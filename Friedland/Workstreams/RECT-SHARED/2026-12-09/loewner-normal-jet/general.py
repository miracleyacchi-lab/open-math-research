"""Exact rank identity between the general Loewner reduction and the original tensor."""
import numpy as np
from dense import nullspace, rank

PRIMES = (1009, 1013)

def rank_pair(a,b,c,prime,curve=False):
    r=(a*b*c+a+b+c-3)//(a+b+c-2)
    rng=np.random.default_rng(2026120900+a*100000+b*1000+c)
    t=np.arange(1,r+1,dtype=np.int64)
    X=np.concatenate([np.ones((r,1),dtype=np.int64),t[:,None],rng.integers(0,1009,(r,a-2),dtype=np.int64)],axis=1)
    if curve:
        X=np.array([[pow(int(v),k,prime) for k in range(a)] for v in t],dtype=np.int64)
    Y=rng.integers(0,1009,(r,b),dtype=np.int64)
    Z=rng.integers(0,1009,(r,c),dtype=np.int64)
    P=nullspace(Y.T,prime).T;Q=nullspace(Z.T,prime).T
    assert P.shape[0]==r-b and Q.shape[0]==r-c
    R=np.einsum('ij,ik->ijk',Y,Z).reshape(r,b*c)%prime
    N=nullspace(R,prime)
    assert not np.any(R@N%prime)
    maps=[]
    for k in range(2,a):
        H=np.zeros((r,r),dtype=np.int64)
        for i in range(r):
            for j in range(i): H[i,j]=H[j,i]=int((X[i,k]-X[j,k])*pow(int(t[i]-t[j])%prime,-1,prime)%prime)
        cols=[]
        for n in N.T:
            M=Y@n.reshape(b,c)%prime@Z.T%prime
            assert not np.any(M.diagonal())
            W=H*M%prime
            cols.append(np.concatenate([(P@W%prime).ravel(),(W@Q.T%prime).ravel()]))
        maps.append(np.stack(cols,axis=1))
    J=np.concatenate(maps,axis=1)
    reduced=J.shape[1]-rank(J,prime)
    cols=[]
    for x,y,z in zip(X,Y,Z):
        cols.extend(np.einsum('i,j,k->ijk',h,y,z).ravel()%prime for h in np.eye(a,dtype=np.int64))
        cols.extend(np.einsum('i,j,k->ijk',x,h,z).ravel()%prime for h in np.eye(b,dtype=np.int64))
        cols.extend(np.einsum('i,j,k->ijk',x,y,h).ravel()%prime for h in np.eye(c,dtype=np.int64))
    original=a*b*c-rank(np.stack(cols,axis=1),prime)
    assert original==reduced
    print(a,b,c,r,prime,'curve' if curve else 'dense',J.shape,'corank',reduced,flush=True)
    return original

if __name__=='__main__':
    cases=[(3,8,9,True),(3,14,20,False),(4,4,5,False),(4,8,14,True),(4,8,14,False),(4,10,14,False),(5,5,6,False),(5,6,10,False),(6,6,7,False),(7,8,10,False),(8,8,9,False)]
    full=0
    for a,b,c,curve in cases:
        for p in PRIMES:full+=rank_pair(a,b,c,p,curve)==0
    print('identity checks',2*len(cases),'full',full,flush=True)
