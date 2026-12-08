# Compact literal triangle replay, same integer recipe as local verify.py first control.
import numpy as np
from numba import njit
@njit
def rank(M,p):
    M=M.copy()%p;n,m=M.shape;r=0
    for j in range(m):
        k=r
        while k<n and M[k,j]==0:k+=1
        if k==n:continue
        for h in range(m):M[k,h],M[r,h]=M[r,h],M[k,h]
        inv=1
        while M[r,j]*inv%p!=1:inv+=1
        for h in range(j,m):M[r,h]=M[r,h]*inv%p
        for k in range(r+1,n):
            q=M[k,j]
            if q:
                for h in range(j,m):M[k,h]=(M[k,h]-q*M[r,h])%p
        r+=1
        if r==n:break
    return r
def main():
    rng=np.random.default_rng(20261208);m=18
    edges=[(0,1),(1,2),(0,2)]
    def rand(n):return rng.integers(1,50,n,dtype=np.int64)
    def emb(x,i):
        z=np.zeros(m,dtype=np.int64);z[6*i:6*i+6]=x;return z
    def k3(x,y,z):return np.kron(np.kron(x,y),z)
    A=np.eye(3,dtype=np.int64);B=np.eye(m,dtype=np.int64)
    def radial(y,z):return [k3(x,y,z) for x in A]
    own=[[(rand(3),rand(6),rand(6)) for _ in range(7)] for _ in range(3)]
    home={i:next(j for j,ed in enumerate(edges) if i in ed) for i in range(3)}
    Y={i:np.zeros(m,dtype=np.int64) for i in range(3)}
    Z={i:np.zeros(m,dtype=np.int64) for i in range(3)}
    pure=[]
    for k,(i,j) in enumerate(edges):
        d=int(home[i]==k)+int(home[j]==k)
        pure.extend((emb(rand(6),k),emb(rand(6),k)) for _ in range(5-d))
        for l in (i,j):
            Y[l]+=emb(rand(6)*(1 if home[l]==k else 7),k)
            Z[l]+=emb(rand(6)*(1 if home[l]==k else 7),k)
    for i in range(3):
        for j in range(3):
            if i!=j:pure.extend((emb(rand(6),i),emb(rand(6),j)) for _ in range(8))
    probes=pure+list(zip(Y.values(),Z.values()))
    assert len(probes)==63
    rows=[]
    for i in range(3):
        for x,y,z in own[i]:
            y,z=emb(y,i),emb(z,i)
            rows+=radial(y,z)+[k3(x,b,z) for b in B]+[k3(x,y,c) for c in B]
    for y,z in probes:rows+=radial(y,z)
    U={i:np.array([1,i+1,(i+1)**2],dtype=np.int64) for i in range(3)}
    for i,j in edges:rows.extend([k3(U[j]-U[i],Y[i],Z[j]),k3(U[j]-U[i],Y[j],Z[i])])
    for p in (1009,1013):
        n=rank(np.array(rows),p);print(p,n);assert n==972
if __name__=='__main__':main()
