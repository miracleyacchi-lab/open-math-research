#!/usr/bin/env python3
"""GF(p) audit of explicit 2n x 2n residual for marked core C(n,n+1).
Mathematical reduction valid over C; GF(p) tests are finite only.
"""
import sys
import numpy as np

def rref_kernel(A,p):
    B=A.copy()%p
    nr,nc=B.shape
    piv=[];r=0
    inverses=np.zeros(p,dtype=np.int64)
    inverses[1:]=[pow(int(i),-1,p) for i in range(1,p)]
    for j in range(nc):
        if r==nr: break
        nz=np.flatnonzero(B[r:,j]);
        if not len(nz):continue
        q=int(nz[0])+r
        if q!=r:B[[q,r],:]=B[[r,q],:]
        B[r,j:]=B[r,j:]*inverses[B[r,j]]%p
        z=B[:,j].copy();z[r]=0
        nzrows=np.flatnonzero(z)
        B[nzrows,j:]=(B[nzrows,j:]-z[nzrows,None]*B[r,j:])%p
        piv.append(j);r+=1
    free=[j for j in range(nc) if j not in set(piv)]
    N=np.zeros((nc,len(free)), dtype=np.int64)
    for b,j in enumerate(free):
        N[j,b]=1
        if piv:
            N[piv,b]=(-B[:len(piv),j])%p
    assert np.all((A@N)%p==0)
    return r,N,free

def residual(n,p=1009,verbose=True):
    m=n+1;R=(n-2)*m*(m-1)//n
    assert R==(n-2)*m*(m-1)//n==(n-2)*(n+1)
    lam=np.arange(1,R+1,dtype=np.int64)
    emaps=[];normals=[];frees=[]
    for idx in range(n):
        cells=[(i,j) for j in range(m) for i in range(m) if i!=j and i!=idx and j!=idx]
        assert len(cells)==R+2
        exps=[i+m*j for i,j in cells]
        mat=np.array([[pow(int(x),e,p) for e in exps] for x in lam],dtype=np.int64)
        rank,N,free=rref_kernel(mat,p)
        assert rank==R,(n,p,idx,rank,R)
        emaps.append({c:k for k,c in enumerate(cells)})
        normals.append(N)
        frees.append(free)
    M=np.zeros((2*n,2*n),dtype=np.int64)
    for i in range(n):
        for idx in range(n):
            if i==idx:continue
            M[i,2*idx:2*idx+2]=normals[idx][emaps[idx][i,n],:]
            M[n+i,2*idx:2*idx+2]=normals[idx][emaps[idx][n,i],:]
    rank,_,_=rref_kernel(M,p)
    if verbose: print(f'C_n_nplus1_RESIDUAL n={n} p={p} dummy={R} base_kernels=2n residual={2*n}x{2*n} rank={rank} deficiency={2*n-rank} free0={frees[0]}')
    return rank, M, normals
if __name__=='__main__':
    for n in list(map(int,sys.argv[1:])) or list(range(3,13)):
        residual(n)
