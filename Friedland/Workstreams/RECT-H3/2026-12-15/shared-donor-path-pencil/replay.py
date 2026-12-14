"""Fixed-core certificates for RECT-H3 path q=1,2,3. All ranks exact mod 1009.
Requires numpy and sympy; numba optional. No seed search or ambient-size loop.
"""
import numpy as np
import sympy as sp
from functools import lru_cache
P=1009

def rank_np(M):
    M=np.array(M,dtype=np.int64)%P;m,n=M.shape;r=0
    for j in range(n):
        if r==m:break
        nz=np.flatnonzero(M[r:,j])
        if not len(nz):continue
        k=r+int(nz[0]);M[[r,k]]=M[[k,r]]
        M[r,j:]=M[r,j:]*pow(int(M[r,j]),-1,P)%P
        M[r+1:,j:]=(M[r+1:,j:]-M[r+1:,j:j+1]*M[r:r+1,j:])%P
        r+=1
    return r
try:
    from numba import njit
    @njit
    def rank(M):
        M=M.copy();m,n=M.shape;r=0
        for j in range(n):
            if r==m:break
            k=r
            while k<m and M[k,j]==0:k+=1
            if k==m:continue
            if k!=r:
                for c in range(j,n):M[r,c],M[k,c]=M[k,c],M[r,c]
            a=M[r,j];b=1007;z=1
            while b:
                if b&1:z=z*a%1009
                a=a*a%1009;b//=2
            for c in range(j,n):M[r,c]=M[r,c]*z%1009
            for i in range(r+1,m):
                z=M[i,j]
                if z:
                    M[i,j]=0
                    for c in range(j+1,n):M[i,c]=(M[i,c]-z*M[r,c])%1009
            r+=1
        return r
except ImportError:
    rank=rank_np

def configuration(q):
    h=2*q+1;K=3*q+2;eye=np.eye(h,dtype=np.int64);lam=[eye[i] for i in range(q)]
    for j in range(q+1):
        v=eye[q+j].copy()
        for i in (j-1,j):
            if 0<=i<q:v-=eye[i]
        lam.extend([eye[q+j],v])
    return tuple(tuple(map(int,row)) for row in lam),h,K
@lru_cache(None)
def nullZ(rows):
    mat=sp.Matrix(rows);out=[]
    for v in mat.nullspace():
        den=sp.ilcm(*[x.q for x in v]);w=[int(den*x) for x in v]
        assert mat*sp.Matrix(w)==sp.zeros(mat.rows,1);out.append(w)
    return out

def check(q,u,v,strip=False):
    lam,h,K=configuration(q);a,b=(u,K) if strip else (K+u,K+v);I=[];J=[];V=[]
    for i in range(a):
        for j in range(b):
            if not strip and ((i==j and i<K) or (i>=K and j>=K)):continue
            constraints=(lam[j],) if strip else tuple(lam[k] for k in (i,j) if k<K)
            for w in nullZ(constraints):I.append(i);J.append(j);V.append(w)
    V=np.array(V,dtype=np.int64);dim=len(I);t=(dim+h-1)//h
    assert dim==(u*K*(h-1) if strip else K*(K-1)*(h-2)+K*(h-1)*(u+v))
    rng=np.random.default_rng(2026121500+q*100000+u*1000+v*10+int(strip)*50000)
    X=rng.integers(0,13,(t,a),dtype=np.int64);Z=rng.integers(0,13,(t,b),dtype=np.int64)
    weights=X[:,I]*Z[:,J];M=(weights[:,None,:]*V.T[None,:,:]).reshape(-1,dim)%P
    f=(dim//h)*h;assert rank(M)==dim and rank(M[:f])==f
    print(q,u,v,strip,dim,f,flush=True)
if __name__=='__main__':
    count=0
    for q in (1,2,3):
        h=2*q+1
        for m in range(h):
            for u in range(m+1 if q<3 else m//2+1):check(q,u,m-u);count+=1
        check(q,h,0,True);count+=1
    assert count==40;print('PASS 40 fixed anchors at floor and ceil')
