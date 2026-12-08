from itertools import product
from random import Random
import numpy as np

def blocks(b,n):
    d=n+b%n
    return [d]+[n]*((b-d)//n)
def s(p,q,n): return (p*q+n-1)//n

def cols(a,p,q,s0,ny,nz,seed=0):
    rng=Random(seed)
    def v(d): return np.array([rng.randrange(1,100) for _ in range(d)],dtype=np.int64)
    def outer(x,y,z): return np.einsum('i,j,k->ijk',x,y,z).ravel()
    ea,eb,ec=(np.eye(d,dtype=np.int64) for d in (a,p,q))
    out=[]
    for _ in range(s0):
        x,y,z=v(a),v(p),v(q)
        out.extend(outer(e,y,z) for e in ea)
        out.extend(outer(x,e,z) for e in eb)
        out.extend(outer(x,y,e) for e in ec)
    for _ in range(ny):
        x,y=v(a),v(p); out.extend(outer(x,y,e) for e in ec)
    for _ in range(nz):
        x,z=v(a),v(q); out.extend(outer(x,e,z) for e in eb)
    return np.array(out,dtype=np.int64)

def rank(M,P):
    M=M.copy()%P; r=0
    for j in range(M.shape[1]):
        ix=np.flatnonzero(M[r:,j]);
        if not len(ix): continue
        i=r+int(ix[0]); M[[r,i]]=M[[i,r]]
        M[r,j:]=(M[r,j:]*pow(int(M[r,j]),-1,P))%P
        M[r+1:,j:]=(M[r+1:,j:]-M[r+1:,j,None]*M[r,j:])%P
        r+=1
        if r==M.shape[0]: break
    return r

def base(n):
    L=n*(n-1); upper=L+2*n-1
    reps={}
    for b in range(n,upper+1):
        for p in set(blocks(b,n)):
            reps.setdefault((b%L,p),b)
    cases=sorted(set((b,c,p,q) for (_,p),b in reps.items() for (_,q),c in reps.items() if b<=c and (b+c-2)%(n-1)==0))
    if n==5:
        cases.remove((7,7,7,7))
        cases.append((7,27,7,7))
    fails=[]
    for b,c,p,q in cases:
        a=(b+c-2)//(n-1); z=s(p,q,n)
        ny=sum(s(p,w,n) for w in blocks(c,n))-z
        nz=sum(s(w,q,n) for w in blocks(b,n))-z
        M=cols(a,p,q,z,ny,nz)
        ranks=[rank(M,P) for P in (1009,1013)]
        if ranks!=[a*p*q]*2:
            R=[rank(cols(a,p,q,z,ny,nz,1),P) for P in (1009,1013)]
            print('INITIAL_FAILURE',n,b,c,p,q,a*p*q,ranks,R,flush=True)
            if R!=[a*p*q]*2: fails.append((b,c,p,q,ranks,R))
    print('BASE',n,'cases',len(cases),'unresolved',len(fails),fails,flush=True)
    return fails

# Explicit universal growth: row constraints leave one scalar polynomial per B coordinate.
# Each slot is a cyclic chunk of at most n indices; every index occurs q times.
def growth(n,p,q,P=1009):
    # full-spark Vandermonde in E* and C*, p,q,s0 < P for these controls
    N=s(p,q,n)
    assert n<=p and max(p,N)<P
    M=np.zeros((N*n,p*q),dtype=np.int64)
    for j in range(N):
        z=np.array([pow(j+1,k,P) for k in range(q)],dtype=np.int64)
        ids=[i%p for i in range(j*n,min((j+1)*n,p*q))]
        assert len(ids)==len(set(ids))
        for i in ids:
            ell=np.array([pow(i+1,k,P) for k in range(n)],dtype=np.int64)
            M[j*n:(j+1)*n,i*q:(i+1)*q]=ell[:,None]*z[None,:]%P
    assert rank(M,P)==p*q,(n,p,q)

if __name__=='__main__':
    import sys
    for n in range(2,13):
        for p,q in product(range(n,2*n),repeat=2): growth(n,p,q)
    print('GROWTH controls passed',sum(n*n for n in range(2,13)),flush=True)
    for n in map(int,sys.argv[1:]):
        assert not base(n)

# General reduced rational density u/n, both long axes multiples of n.
def rational_base(u,n):
    h=n-u; N=0; fails=[]
    for B in range(1,h+1):
        for C in range(B,h+1):
            b,c=n*B,n*C
            if u*(b+c-2)%h: continue
            a=u*(b+c-2)//h
            M=cols(a,n,n,u*n,u*n*(C-1),u*n*(B-1))
            R=[rank(M,P) for P in (1009,1013)]
            print('RATIONAL_BASE',u,n,a,b,c,R,a*n*n,flush=True)
            N+=1
            if R!=[a*n*n]*2: fails.append((a,b,c,R))
    print('RATIONAL_SUMMARY',u,n,N,fails,flush=True)
    return fails
