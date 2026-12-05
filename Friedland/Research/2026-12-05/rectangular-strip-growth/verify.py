"""Integer-only certificates for rectangular Fourier strips and critical square seeds.
Each tested seed uses common roots and actual rank-one probes; only invertible
Fourier row operations and exact nullspace elimination are used in the reduction.
"""
import numpy as np
from numba import njit
from random import Random
from math import isqrt
import sys

@njit
def echelon(A,p,inv, want_kernel=False):
    A=A.copy(); rows,cols=A.shape; r=0
    piv=np.empty(min(rows,cols),np.int64)
    for j in range(cols):
        i=r
        while i<rows and A[i,j]==0:i+=1
        if i==rows:continue
        for z in range(j,cols):A[r,z],A[i,z]=A[i,z],A[r,z]
        v=inv[A[r,j]]
        for z in range(j,cols):A[r,z]=A[r,z]*v%p
        for i in range(r+1,rows):
            v=A[i,j]
            if v:
                for z in range(j+1,cols):A[i,z]=(A[i,z]-v*A[r,z])%p
                A[i,j]=0
        piv[r]=j;r+=1
        if r==rows:break
    if not want_kernel:return r,np.zeros((0,0),np.int64)
    K=np.zeros((cols,cols-r),np.int64); pi=0; f=0
    for j in range(cols):
        if pi<r and piv[pi]==j:pi+=1;continue
        K[j,f]=1
        for i in range(r-1,-1,-1):
            z=piv[i];s=0
            for h in range(z+1,cols):s=(s+A[i,h]*K[h,f])%p
            K[z,f]=(-s)%p
        f+=1
    return r,K

def rk(A,p,inv):return echelon(A,p,inv)[0]
def prime(x):return x>=2 and all(x%d for d in range(2,isqrt(x)+1))
def field(n,p0):
    p=((p0-1+n-1)//n)*n+1
    while not prime(p):p+=n
    z=next(pow(i,(p-1)//n,p) for i in range(2,p) if len({pow(pow(i,(p-1)//n,p),j,p) for j in range(n)})==n)
    inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],np.int64)
    return p,z,inv

def block(roots,ends,A,w,p):
    """A acts on each scalar polynomial; roots/ends are corresponding paired roots."""
    n=len(roots); m=len(A); M=np.zeros((m*w,n*(w-2)),np.int64)
    for i,(u,v) in enumerate(zip(roots,ends)):
        f=np.array([u*v,-u-v,1],np.int64)%p
        for h in range(w-2):
            for j in range(m):M[j*w+h:j*w+h+3,i*(w-2)+h]=A[j,i]*f%p
    return M

def literal_matrix(roots,ends,probes,w,p,diagonal=False):
    entries=[(i,j) for i in range(len(roots)) for j in range(len(ends)) if not(diagonal and i==j)]
    M=np.zeros((len(probes)*w,len(entries)*(w-2)),np.int64)
    for c,(i,j) in enumerate(entries):
        u,v=roots[i],ends[j];f=np.array([u*v,-u-v,1],np.int64)%p
        for q,(x,y) in enumerate(probes):
            a=x[i]*y[j]%p
            for h in range(w-2):M[q*w+h:q*w+h+3,c*(w-2)+h]=a*f%p
    return M

def strip(n,b,w,p0):
    p,z,inv=field(n,p0);rng=Random(113*n+1723*b+19531*w+p)
    roots=rng.sample(range(1,p),n+b);u=roots[:n];v=roots[n:]
    m=b*(w-2)//w; assert m*w==b*(w-2)
    for trial in range(3):
        # A indexed by short-side j, not by shift: shared literal amplitudes.
        A=np.array([[rng.randrange(1,p) for j in range(b)] for h in range(m)],np.int64)
        if all(rk(block([u[(s+j)%n] for j in range(b)],v,A,w,p),p,inv)==m*w for s in range(n)):break
        print('STRIP_RETRY',n,b,w,p,trial,flush=True)
    else:raise AssertionError('strip')
    probes=[([pow(z,d*i,p) for i in range(n)],[int(A[h,j])*pow(z,-d*j,p)%p for j in range(b)]) for h in range(m) for d in range(n)]
    D=n*b*(w-2); direct=False
    if D<=750:
        M=literal_matrix(u,v,probes,w,p)
        assert rk(M,p,inv)==D and rk(M.T.copy(),p,inv)==D; direct=True
    return D,trial,direct

def seed(k,w,p0):
    p,z,inv=field(k,p0);rng=Random(5721*k+377*w+p)
    u=rng.sample(range(1,p),k);D=k*(k-1)*(w-2);q0=D//w;q1=(D+w-1)//w
    if w==2:return (D,q0,q1,0,0,0)
    if (k,w)==(4,3):
        for trial in range(3):
            probes=[([rng.randrange(1,p) for i in range(k)],[rng.randrange(1,p) for i in range(k)]) for _ in range(q1)]
            M=literal_matrix(u,u,probes,w,p,True)
            if rk(M,p,inv)==D and rk(M[:q0*w],p,inv)==q0*w:break
            print('EXCEPTION_RETRY',k,w,p,trial,flush=True)
        else:raise AssertionError('exception')
        return D,q0,q1,trial,0,1
    m=k*(w-2)//w; d=k*(w-2)%w; R=(k-1)*d
    for trial in range(5):
        A=np.array([[rng.randrange(1,p) for i in range(k)] for j in range(m+bool(d))],np.int64)
        residual=[]; ok=True
        for s in range(1,k):
            M=block(u,[u[(i-s)%k] for i in range(k)],A,w,p)
            B=M[:m*w]; rank,K=echelon(B,p,inv,True)
            if rank!=m*w or K.shape[1]!=d:ok=False;break
            assert np.all(B@K%p==0)
            if d:residual.append(M[m*w:]@K%p)
        if ok and d:
            full=np.concatenate([np.concatenate([pow(z,h*s,p)*M%p for s,M in enumerate(residual,1)],axis=1) for h in range((R+w-1)//w)],axis=0)
            for q in {R//w,(R+w-1)//w}:
                if rk(full[:q*w],p,inv)!=min(q*w,R):ok=False;break
        if ok:break
        print('SEED_RETRY',k,w,p,trial,flush=True)
    else:raise AssertionError(('seed',k,w,p))
    # Direct actual probes for small matrices, independent of Fourier elimination.
    direct=0
    if D<=480:
        probes=[([int(A[h,i])*pow(z,j*i,p)%p for i in range(k)],[pow(z,-j*i,p) for i in range(k)]) for h in range(m+bool(d)) for j in range(k-1)][:q1]
        M=literal_matrix(u,u,probes,w,p,True)
        assert rk(M,p,inv)==D and rk(M[:q0*w],p,inv)==q0*w
        assert rk(M.T.copy(),p,inv)==D;direct=1
    return D,q0,q1,trial,R,direct

def audit(W):
    strips=direct_strips=strip_retries=0
    for w in range(3,10):
        for b in sorted({w,2*w, w//2 if w%2==0 else w}):
            for n in {b,b+1,b+3}:
                for p0 in (10000,20000):
                    D,t,direct=strip(n,b,w,p0);strips+=1;direct_strips+=direct;strip_retries+=t
    print('PASS strips',strips,'direct',direct_strips,'retries',strip_retries,flush=True)
    count=directs=retries=nondiv=0
    for w in range(2,W+1):
        for k in range(w,2*w):
            for p0 in (10000,20000):
                D,q0,q1,t,R,direct=seed(k,w,p0)
                assert q0==D//w and q1==(D+w-1)//w
                count+=1;directs+=direct;retries+=t;nondiv+=bool((2*k)%w)
        print('PASS width',w,'cumulative seeds',count,'nondivisible',nondiv,'direct',directs,'retries',retries,flush=True)
    # Growth arithmetic: arbitrary k>=w, w | 2b, n>=b; exact quotient shift.
    rng=Random(20261205)
    for _ in range(20000):
        w=rng.randrange(2,1000);k=rng.randrange(w,100000);b=w
        D=lambda n:n*(n-1)*(w-2)
        B=(w-1)*(w-2)+2*k*(w-2)
        assert D(k+w)-D(k)==w*B
        assert D(k+w)//w==D(k)//w+B
        assert (D(k+w)+w-1)//w==(D(k)+w-1)//w+B
        seedk=w+k%w;assert w<=seedk<2*w and (k-seedk)%w==0
    print('PASS growth arithmetic 20000',flush=True)
if __name__=='__main__':audit(int(sys.argv[1]) if len(sys.argv)>1 else 12)
