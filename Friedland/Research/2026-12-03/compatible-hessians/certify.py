"""Offline exact finite-field certificates. Blocked floating-point products are
integer-exact: all entries are residues, and every dot product is bounded
by 256*(p-1)**2 < 2**53; rounding is checked before modular reduction.
Ranks are lower bounds for the corresponding complex generic rank.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='4'
os.environ['OMP_NUM_THREADS']='4'
from pathlib import Path
import sys,json
import numpy as np
from rank_helpers import rr,null,rank
from bounds import bound
ROOT=Path(__file__).parent

def modprod(A,B,p):
    assert A.shape[1]<=256 and A.shape[1]*(p-1)**2<2**53
    C=A.astype(np.float64)@B.astype(np.float64)
    # Every arithmetic intermediate is an integer in the exactly representable range.
    assert np.all(C==np.rint(C))
    return C.astype(np.int64)%p

def blockrank(A,p,block=128):
    A=np.asarray(A,dtype=np.int64)%p; total=0; fallback=0
    while min(A.shape)>0:
        n,m=A.shape;k=min(block,n,m)
        R,P=rr(np.hstack([A[:k,:k],np.eye(k,dtype=np.int64)]),p,True)
        if len(P)==k and np.array_equal(P,np.arange(k)):
            inv=R[:,k:];assert np.array_equal((inv@A[:k,:k])%p,np.eye(k,dtype=np.int64))
            if k==min(n,m):return total+k,fallback
            T=modprod(inv,A[:k,k:],p)
            A=(A[k:,k:]-modprod(A[k:,:k],T,p))%p;total+=k
        else:
            # Always valid, including a singular panel or a deficient matrix.
            fallback+=1
            nz=np.flatnonzero(A[:,:k].any(axis=0))
            if not len(nz): A=A[:,k:];continue
            j=int(nz[0]);i=int(np.flatnonzero(A[:,j])[0]);A[[0,i],:]=A[[i,0],:];A[:,[0,j]]=A[:,[j,0]]
            v=pow(int(A[0,0]),-1,p);top=A[0,1:]*v%p
            A=(A[1:,1:]-A[1:,0,None]*top[None,:])%p;total+=1
    return total,fallback

def reduced(X,Y,Z,p):
    r,a=X.shape;b=Y.shape[1];c=Z.shape[1]
    V=null(np.einsum('ri,rj->rij',X,Y).reshape(r,-1),p)
    assert V.shape[1]==a*b-r
    rows=[]
    for x,y,z in zip(X,Y,Z):
        C=np.vstack([np.kron(np.eye(a,dtype=np.int64),y[None,:]),np.kron(x[None,:],np.eye(b,dtype=np.int64))])@V%p
        R,P=rr(C,p,True);assert len(P)==a+b-2
        rows.append(np.hstack([int(t)*R[:len(P)]%p for t in z]))
    Q=np.vstack(rows)
    k,fb=blockrank(Q,p)
    return r*c+k,Q.shape,fb

def regress():
    rng=np.random.default_rng(20261203);n=0
    for p in (101,1009,1013):
      for a,b,k in [(3,7,1),(12,8,5),(20,20,10),(33,47,19),(80,64,64),(140,155,97),(161,150,149)]:
        for mode in (0,1):
          A=(rng.integers(0,p,(a,k))@rng.integers(0,p,(k,b)))%p if mode==0 else rng.integers(0,p,(a,b))
          f,fb=blockrank(A,p,block=16);g=rank(A,p);assert f==g
          n+=1
    print('BLOCK_REGRESSION',n,flush=True)

def witness(index,p,replay=False):
    row=json.loads((ROOT/'scan.json').read_text())['candidates'][index]
    N,a,b,c,r,slack,old,new,*_=row;tag=f'{a}_{b}_{c}_{p}'
    fpath=ROOT/f'witness_{tag}.npz'
    if replay:
        data=np.load(fpath); X,Y,Z=[data[k] for k in ('X','Y','Z')]
        # Simultaneously reverse all summands and coordinates for independent pivot choices.
        X,Y,Z=[A[::-1,::-1].copy() for A in (X,Y,Z)]
    else:
        rng=np.random.default_rng(20261203+100000*a+1000*b+10*c+p)
        X,Y,Z=[rng.integers(0,p,(r-1,d),dtype=np.int64) for d in (a,b,c)]
    v,sh,fb=reduced(X,Y,Z,p)
    assert v==(r-1)*(a+b+c-2),(v,r,sh)
    assert 0<N-v==slack<=new and old<slack
    if not replay:np.savez_compressed(fpath,X=X,Y=Y,Z=Z)
    print('REPLAY' if replay else 'WITNESS',dict(shape=(a,b,c),p=p,r=r,rank=v,residual=N-v,previous=old,new=new,reduced_shape=sh,fallback_pivots=fb),flush=True)

if __name__=='__main__':
    if sys.argv[1]=='regress':regress()
    else:witness(int(sys.argv[2]),int(sys.argv[3]),sys.argv[1]=='replay')
