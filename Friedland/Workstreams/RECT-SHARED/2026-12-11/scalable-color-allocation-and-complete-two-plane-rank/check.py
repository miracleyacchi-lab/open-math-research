"""Exact small generic-rank checks (same deterministic factors as executed check.py)."""
import itertools
import numpy as np
PRIMES=(1009,1013)
def rank(M,p):
    A=np.array(M,dtype=np.int64,copy=True)%p;k=0
    for j in range(A.shape[1]):
        nz=np.flatnonzero(A[k:,j])
        if not len(nz):continue
        i=int(nz[0])+k;A[[k,i]]=A[[i,k]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
        A[k+1:,j:]=(A[k+1:,j:]-A[k+1:,j,None]*A[k,j:])%p
        k+=1
        if k==A.shape[0]:break
    return k
def formula(t,c,n,m,u,v):
    if n>=t:
        E=max(0,2*t-n)
        return max(0,max(0,c-m-u)*E-v*min(2,E))
    L=m+u;U=t-n
    if L>=c:
        nu=max(0,2*c-L)
        return max(0,U*nu-v*min(2,nu))
    F=c-L;B=U*F;D=2*B+n*F+U*L
    M=max(F if n else 0,U if L else 0,F+U if m else 0)
    return max(0,D-2*v,B+M-v)
def tensor(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()
def build(t,c,n,m,u,v):
    rng=np.random.default_rng(202612111042+10000019*t+100003*c+1009*n+101*m+17*u+v)
    A,B,C=[np.eye(k,dtype=np.int64) for k in (2,t,c)];cols=[]
    for i in range(n):
        x,y=rng.integers(1,1000,2),rng.integers(1,1000,t)
        cols.extend(tensor(x,y,w) for w in C)
        if i<m:
            z=rng.integers(1,1000,c)
            cols.extend(tensor(xx,y,z) for xx in A)
            cols.extend(tensor(x,yy,z) for yy in B)
    for _ in range(u):
        x,z=rng.integers(1,1000,2),rng.integers(1,1000,c)
        cols.extend(tensor(x,y,z) for y in B)
    for _ in range(v):
        y,z=rng.integers(1,1000,t),rng.integers(1,1000,c)
        cols.extend(tensor(x,y,z) for x in A)
    return np.array(cols,dtype=np.int64).reshape(-1,2*t*c).T
def cases():
    for t,c in itertools.product(range(1,5),repeat=2):
        for n in range(t+1):
            for m in range(n+1):
                for L in range(m,2*c+1):
                    u=L-m;vset={0,1,t*c,max(0,t*c-1)}
                    if L<=c:
                        U,F=t-n,c-L;B=U*F;D=2*B+n*F+U*L
                        M=max(F if n else 0,U if L else 0,F+U if m else 0)
                        vset.update([max(0,(D+1)//2-1),(D+1)//2,max(0,B+M-1),B+M])
                    else:
                        nu=max(0,2*c-L)
                        if nu:vset.update([max(0,(U*nu+min(2,nu)-1)//min(2,nu)-1),(U*nu+min(2,nu)-1)//min(2,nu)])
                    for v in sorted(vset):yield t,c,n,m,u,v
if __name__=='__main__':
    total=0;exact=[0,0];both=0
    for tup in cases():
        t,c,n,m,u,v=tup;expected=formula(*tup)
        M=build(*tup);vals=[2*t*c-rank(M,p) for p in PRIMES]
        assert min(vals)==expected,(tup,expected,vals)
        for i,x in enumerate(vals):exact[i]+=x==expected
        if any(x!=expected for x in vals):print('nonmaximal fixed tuple',tup,expected,vals)
        total+=1
    print('profiles',total,'per-prime exact',exact)
