"""Literal Jacobian and one-arm prefix certificates, exact prime arithmetic."""
import numpy as np
from numba import njit
import itertools

@njit
def insert(rows, basis, p, inv, rank):
    for i in range(rows.shape[0]):
        v=rows[i].copy()
        for j in range(len(v)):
            c=v[j]
            if c==0: continue
            if basis[j,j]==0:
                for k in range(j,len(v)): v[k]=v[k]*inv[c]%p
                basis[j]=v
                rank+=1
                break
            for k in range(j,len(v)): v[k]=(v[k]-c*basis[j,k])%p
    return rank

def rows(x,y,z,axes):
    out=[]
    for ax in axes:
        for e in np.eye((len(x),len(y),len(z))[ax],dtype=np.int64):
            fs=[x,y,z];fs[ax]=e
            out.append(np.einsum('i,j,k->ijk',*fs).ravel())
    return np.array(out,dtype=np.int64)

def run_tile(b,c,t,v,diag,p,seed):
    # diagonal: t=v, full tangents. cross: t row-block marks, v column-block marks.
    rng=np.random.default_rng(seed)
    def rand(n): return rng.integers(1,p,size=n,dtype=np.int64)
    N=3*b*c; basis=np.zeros((N,N),dtype=np.int64)
    inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    if diag:
        D=N-t*(b+c+1)
        rr=np.concatenate([rows(rand(3),rand(b),rand(c),(0,1,2)) for i in range(t)])
    else:
        D=N-t*c-v*b
        rr=np.concatenate([rows(rand(3),rand(b),np.zeros(c,dtype=np.int64),(2,)) for i in range(t)]+[rows(rand(3),np.zeros(b,dtype=np.int64),rand(c),(1,)) for i in range(v)])
    assert D>=0,(b,c,t,v,diag,D)
    r=insert(rr%p,basis,p,inv,0)
    if r!=N-D:return False,('base',r,N-D)
    for e in range(1,(D+2)//3+1):
        r=insert(rows(np.zeros(3,dtype=np.int64),rand(b),rand(c),(0,))%p,basis,p,inv,r)
        if r!=min(N,N-D+3*e):return False,('prefix',e,r,min(N,N-D+3*e))
    return True, D

def templates():
    ordinary=[(3,3),(9,12)]
    residual=[(m,m+u) for u in range(2,5) for m in range(3*u,3*u+3)] + [(m,m+1) for m in (5,6,7)]
    # u=0 is prior theorem; not needed for new range.
    types=ordinary+residual
    yield from [(b,b,t,t,True) for b,t in types]
    yield from [(b,c,t,v,False) for (b,t),(c,v) in itertools.combinations_with_replacement(ordinary,2)]
    yield from [(b,c,t,v,False) for (b,t),(c,v) in itertools.product(ordinary,residual)]

if __name__=='__main__':
    total=0; retries=0; failed=[]
    for p in (1009,1013):
        for i,args in enumerate(templates()):
            for trial in range(5):
                seed=100000*p+100*i+trial
                ok,detail=run_tile(*args,p,seed)
                if ok:break
                print('FAIL attempt',p,args,seed,detail,flush=True);retries+=1
            if not ok:failed.append((p,args,detail));continue
            total+=1;print('PASS',p,args,'seed',seed,'D',detail,flush=True)
    print('SUMMARY',total,'passed',retries,'failed attempts','unresolved',failed,flush=True)
    assert not failed
