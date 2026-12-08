"""Compact replay of the executed structured first-jet checks.
Requires numpy. Build rref.cpp using:
g++ -O3 -march=native -fPIC -shared rref.cpp -o /tmp/friedland_slope_rref.so
OPENBLAS_NUM_THREADS=1 python -u compact_replay.py
This compact rewrite was not separately executed at publication.
"""
import ctypes as c
import numpy as np
lib=c.CDLL('/tmp/friedland_slope_rref.so')
lib.rr.argtypes=[c.POINTER(c.c_uint32),c.c_int,c.c_int,c.POINTER(c.c_int),c.c_int,c.c_int]
lib.rr.restype=c.c_int

def rank(M,p):
    M=np.ascontiguousarray(M%p,dtype=np.uint32)
    nr,nc=M.shape; piv=np.empty(min(nr,nc),np.int32)
    out=lib.rr(M.ctypes.data_as(c.POINTER(c.c_uint32)),nr,nc,piv.ctypes.data_as(c.POINTER(c.c_int)),0,p)
    assert out>=0
    return out

def test(a,m,p):
    r=(a*m*m+a+2*m-3)//(a+2*m-2)
    rng=np.random.default_rng(6120901+a*100+m)
    X=rng.integers(1,997,(r,a));W=rng.integers(1,997,(r,m))
    A=np.eye(a,dtype=np.int64);B=np.eye(m,dtype=np.int64)
    sj,sk=np.triu_indices(m);aj,ak=np.triu_indices(m,1)
    wedge=lambda v,w:v[aj]*w[ak]-w[aj]*v[ak]
    prod=lambda x,z:np.outer(x,z).ravel()
    h=m-2*r//a
    b=next(j for j in range(min(a,m-1)+1) if (a-j)*(m-1-j)<=r-j)
    assert b*h<=r
    U=np.zeros_like(W)
    for j in range(h):U[j*b:(j+1)*b,j]=1
    S=[];K=[];C=[]
    for x,w,u in zip(X,W,U):
        S.extend(prod(e,w[sj]*w[sk]) for e in A)
        S.extend(prod(x,z[sj]*w[sk]+w[sj]*z[sk]) for z in B[1:])
        K.extend(prod(x,wedge(z,w)) for z in B[1:])
        C.extend(prod(e,wedge(u,w)) for e in A)
        C.extend(prod(x,wedge(u,z)) for z in B[1:])
    S=np.array(S).T%p;K=np.array(K).T%p;C=np.array(C).T%p
    aug=rank(np.concatenate([K,C],axis=1),p)
    assert aug==K.shape[0]
    J=np.block([[S,np.zeros((S.shape[0],K.shape[1]),np.int64)],[C,K]])
    got=rank(J,p)
    assert got==a*m*m
    print(f'structured GF{p} {a}x{m}x{m} r={r} h={h} b={b} support={b*h} alt={aug}/{K.shape[0]} joint={got}/{a*m*m}',flush=True)

if __name__=='__main__':
    for p in (1009,1013):
        for a,m in [(9,9),(9,10),(11,11),(11,12),(15,17)]:test(a,m,p)
