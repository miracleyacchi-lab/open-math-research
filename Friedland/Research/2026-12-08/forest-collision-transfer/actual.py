import numpy as np
from numba import njit

@njit
def rank_mod(M,p):
    M=M.copy()%p
    n,m=M.shape;r=0
    for j in range(m):
        k=r
        while k<n and M[k,j]==0:k+=1
        if k==n:continue
        for h in range(j,m):
            M[k,h],M[r,h]=M[r,h],M[k,h]
        inv=1
        while (M[r,j]*inv)%p!=1:inv+=1
        for h in range(j,m):M[r,h]=(M[r,h]*inv)%p
        for k in range(r+1,n):
            q=M[k,j]
            if q:
                for h in range(j,m):M[k,h]=(M[k,h]-q*M[r,h])%p
        r+=1
        if r==n:break
    return r

def kron3(x,y,z):return np.kron(np.kron(x,y),z)
def tangent(x,y,z):
    a,m=len(x),len(y);A=np.eye(a,dtype=np.int64);W=np.eye(m,dtype=np.int64)
    return [kron3(e,y,z) for e in A]+[kron3(x,e,z) for e in W]+[kron3(x,y,e) for e in W]

def main():
    # G=2, D=1, v=2, t_receiver=14, t_donor=12, m=12, r=40.
    # Two triples share labels across colors but each color is a matching.
    a,m,r=8,12,40; rng=np.random.default_rng(20261208)
    X=np.zeros((r,a),dtype=np.int64);X[:14,:3]=rng.integers(1,100,(14,3));X[14:28,3:6]=rng.integers(1,100,(14,3));X[28:,6:]=rng.integers(1,100,(12,2))
    X[29:31]=X[28];X[32:34]=X[31]
    Y=rng.integers(1,100,(r,m));Z=rng.integers(1,100,(r,m));U=np.zeros_like(X);edges=[]
    for i in (28,31):
        v=np.zeros(a,dtype=np.int64);v[:3]=rng.integers(1,100,3)
        w=np.zeros(a,dtype=np.int64);w[3:6]=rng.integers(1,100,3)
        U[i+1]=v;U[i+2]=v+w
        edges.extend([(i,i+1),(i+1,i+2)])
    base=np.array([v for i in range(r) for v in tangent(X[i],Y[i],Z[i])]);jet=[]
    for i,j in edges:
        for k,l in [(i,j),(j,i)]:
            q=kron3(U[j]-U[i],Y[k],Z[l]);jet.append(q)
            assert np.array_equal(kron3(X[j]+U[j],Y[k],Z[l])-kron3(X[i]+U[i],Y[k],Z[l]),q)
    actual=np.array([v for i in range(r) for v in tangent(X[i]+U[i],Y[i],Z[i])]);aug=np.vstack([base,jet])
    for p in [1009,1013]:
        ranks=tuple(rank_mod(M,p) for M in [base,aug,actual]);print('GF',p,'base/augmented/actual',ranks,flush=True);assert ranks==(1144,1152,1152)
if __name__=='__main__':main()
