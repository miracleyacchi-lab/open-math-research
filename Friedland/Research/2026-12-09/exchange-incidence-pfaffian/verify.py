"""Exact arithmetic and actual shared-factor exchange-penc il tests.
No finite test is used as a proof of the unbounded statement.
Run: python3 verify.py --arithmetic / --actual
"""
import argparse
from math import isqrt
import numpy as np
from numba import njit


def params(a,m):
    r=(a*m*m+a+2*m-3)//(a+2*m-2)
    return r,(m-1)*(a*m-2*r)//2,r*(a+2*m-2)-a*m*m

def reserve(a,m,s):
    q=s//a; u=m-2*q; d=2+a%2
    return max(s-q-(m-q)*(m-q+1)//2,s-d*q-u*(m+1)//2)

def threshold(a,m,r):
    # largest k with k(a+m-2-k)<=r-1
    lo,hi=0,min(a-1,m-1)
    while lo<hi:
        k=(lo+hi+1)//2
        if k*(a+m-2-k)<=r-1:lo=k
        else:hi=k-1
    return lo

def max_full(a,m,r):
    lo,hi=0,r
    while lo<hi:
        i=(lo+hi+1)//2
        if reserve(a,m,r-i)>=0:lo=i
        else:hi=i-1
    return lo

def arithmetic():
    n=0;large=0;small_support=0; hybrid=0
    for a in range(9,701):
        for m in list(range(a,3*a+1))+[4*a,10*a,100*a,10000*a]:
            r,delta,sig=params(a,m)
            k=threshold(a,m,r)
            assert r>=m and 0<=delta and 0<=sig<a+2*m-2
            assert k>=a//6
            assert k*(a+m-2-k)<=r-1
            if k<min(a-1,m-1):assert (k+1)*(a+m-3-k)>r-1
            if a>=257:
                ell=a*a//32
                assert reserve(a,m,r-ell)>=0,(a,m,r,ell)
                large+=1
                if a<=m<=2*a:
                    # all coefficients of the claimed lower gap are exact.
                    assert 551*a*a-135520*a-51200>0
                else:assert 5*a*a-126*a+32>0
            if a>=512 and m<=2*a:
                p=d=a//5
                P=p*(a-p)+d*(m-d)+p*d*(d-1)//2-1
                assert (a*a//32)*(a//6+1)>P
                small_support+=1
            if a<36:
                i=max_full(a,m,r);j=reserve(a,m,r-i)
                assert j>=0 and i+j<=r
                if i<r:assert reserve(a,m,r-i-1)<0
                assert reserve(a,m,r)>=i
                hybrid+=1
            n+=1
    print('arithmetic profiles',n,'large reserve',large,'small support bound',small_support,'optimized mixed deletion controls',hybrid,flush=True)
    for a,m in [(9,9),(11,12),(15,17),(17,18),(31,32),(257,258),(513,514),(1025,1026)]:
        r,d,sig=params(a,m); k=threshold(a,m,r);ell=max_full(a,m,r)
        print('profile',a,m,'r',r,'delta',d,'slack',sig,'k',k,'full_delete',ell,'radial_delete',reserve(a,m,r),'incidence lower',ell*(k+1),flush=True)

@njit(cache=False)
def inv(a,p):
    b=p;x=1;y=0
    while b:
        q=a//b;a,b=b,a-q*b;x,y=y,x-q*y
    return x%p
@njit(cache=False)
def reduce(M,p,full):
    M=M.copy()%p;nr,nc=M.shape
    piv=np.empty(min(nr,nc),np.int64);j=0
    for i in range(nc):
        if j==nr:break
        k=j
        while k<nr and M[k,i]==0:k+=1
        if k==nr:continue
        if k!=j:
            tmp=M[j].copy();M[j]=M[k];M[k]=tmp
        d=inv(M[j,i],p)
        for z in range(i,nc):M[j,z]=M[j,z]*d%p
        for k in range(0 if full else j+1,nr):
            if k==j:continue
            c=M[k,i]
            if c:
                for z in range(i,nc):M[k,z]=(M[k,z]-c*M[j,z])%p
        piv[j]=i;j+=1
    return M,piv[:j]
def rank(M,p):return len(reduce(np.asarray(M,np.int64),p,False)[1])
def null(M,p):
    R,piv=reduce(np.asarray(M,np.int64),p,True);n=M.shape[1];free=np.setdiff1d(np.arange(n),piv)
    Z=np.zeros((n,len(free)),np.int64);Z[free,np.arange(len(free))]=1;Z[piv,:]=-R[:len(piv),free]%p
    assert not np.any(M@Z%p)
    return Z

def actual_case(a,m,p):
    r,delta,sig=params(a,m);n=a+m
    rng=np.random.default_rng(2026120904+100*a+m)
    X=rng.integers(1,997,(r,a));W=rng.integers(1,997,(r,m))
    A=np.eye(a,dtype=np.int64);B=np.eye(m,dtype=np.int64)
    sj,sk=np.triu_indices(m);aj,ak=np.triu_indices(m,1)
    def prod(x,z):return np.outer(x,z).ravel()
    def wedge(u,v):return u[aj]*v[ak]-v[aj]*u[ak]
    S=np.array([col for x,w in zip(X,W) for col in ([prod(e,w[sj]*w[sk]) for e in A]+[prod(x,v[sj]*w[sk]+w[sj]*v[sk]) for v in B])]).T%p
    K=np.array([prod(x,wedge(v,w)) for x,w in zip(X,W) for v in B]).T%p
    N=null(S,p);Q=null(K.T,p)
    assert Q.shape[1]==delta and N.shape[1]==delta+sig+r
    # test exact retained-column ranks with selected actual deletions
    ell=max_full(a,m,r);cases=sorted(set([(ell,0),(0,reserve(a,m,r)),(ell//2,reserve(a,m,r-ell//2))]))
    for i,j in cases:
        keep=np.ones(r*n,dtype=bool);keep[:i*n]=False
        for z in range(i,i+j):keep[z*n:z*n+a]=False
        assert rank(S[:,keep],p)==S.shape[0],(a,m,p,i,j)
    # One conormal over each field using identical factor integers.
    # The conormal coefficients themselves naturally differ by field.
    F=(Q@rng.integers(1,997,Q.shape[1])%p).reshape(a,-1)
    assert np.any(F)
    # Matrices of F as a-skew forms: F(x,u,v)=(x@F) dot (u wedge v).
    mats=np.zeros((a,m,m),np.int64);mats[:,aj,ak]=F;mats[:,ak,aj]=-F
    D=np.zeros((r*n,r*m),np.int64);local=[]
    k=threshold(a,m,r)
    for z,(x,w) in enumerate(zip(X,W)):
        # B_z(u)=F(.,u,w); A_z(u)=F(x,u,.)
        Bz=np.einsum('ijk,k->ij',mats,w)%p
        Az=np.einsum('i,ijk->kj',x,mats)%p
        assert not np.any(Az@w%p) and not np.any(x@Bz%p) and not np.any(Bz@w%p)
        beta=rank(Bz,p);alpha=rank(Az,p);gamma=rank(Bz@null(Az,p)%p,p)
        assert (beta==0 or beta>=k+1) and alpha%2==0
        assert gamma>=max(0,beta-alpha)
        assert rank(np.vstack([Bz,Az]),p)==alpha+gamma
        D[z*n:z*n+a,z*m:(z+1)*m]=Bz;D[z*n+a:(z+1)*n,z*m:(z+1)*m]=Az
        local.append((alpha,beta,gamma))
    rho=rank(N.T@D%p,p)
    for i,j in cases:
        bound=sum(alpha+gamma for alpha,beta,gamma in local[:i])+sum(gamma for alpha,beta,gamma in local[i:i+j])
        assert rho>=bound,(a,m,p,rho,bound)
    assert rho>=ell*(k+1)
    # Rank equivalence with the nonredundant S columns: the removed
    # long column corresponds to e_0, w_0 is nonzero in these primes.
    assert np.all(W[:,0]%p!=0)
    keep=np.array([z*n+h for z in range(r) for h in list(range(a))+list(range(a+1,n))])
    Nr=null(S[:,keep],p)
    assert rank(Nr.T@D[keep,:]%p,p)==rho
    print('actual',a,m,p,'rank S',S.shape[0],'delta',delta,'rank Phi_F',rho,'deletions',cases,'min active beta',min(b for _,b,_ in local if b),'local rank triples',sorted(set(local)),flush=True)
    return len(cases)

def actual():
    n=0
    for a,m in [(9,9),(9,10),(11,12)]:
        for p in (1009,1013):n+=actual_case(a,m,p)
    print('total actual deletion rank checks',n,'actual profile/prime systems',6,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--arithmetic',action='store_true');p.add_argument('--actual',action='store_true');args=p.parse_args()
    if args.arithmetic:arithmetic()
    if args.actual:actual()
