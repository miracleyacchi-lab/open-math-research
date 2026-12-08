"""Literal rank-one basis and differential checks over prime fields."""
import numpy as np
from itertools import product

def rref(A,P):
    A=np.array(A,dtype=np.int64,copy=True)%P
    i=0; piv=[]
    for j in range(A.shape[1]):
        nz=np.flatnonzero(A[i:,j])
        if not len(nz): continue
        ii=i+nz[0]; A[[i,ii]]=A[[ii,i]]
        A[i]=A[i]*pow(int(A[i,j]),-1,P)%P
        ids=np.arange(len(A))!=i
        A[ids]=(A[ids]-A[ids,j,None]*A[i])%P
        piv.append(j); i+=1
        if i==len(A):break
    return A,piv

def rank(A,P):return len(rref(A,P)[1])
def inv(A,P):
    n=len(A); R,piv=rref(np.column_stack((A,np.eye(n,dtype=np.int64))),P)
    assert piv==list(range(n));return R[:,n:]

def chart(q,p,w,k,P,mode,seed=170):
    d=q+p; W=np.eye(w,dtype=np.int64); A=np.eye(d,dtype=np.int64); y=np.ones(w,dtype=np.int64)
    rng=np.random.default_rng(seed)
    l=np.ones((q,w),dtype=np.int64) if mode=='root' else np.array([[pow(i+1,j,P) for j in range(w)] for i in range(q)],dtype=np.int64)
    assert np.all(l%P) and np.all(l@y%P)
    N=np.array([[(W[s+1]-l[a,s+1]*pow(int(l[a,0]),-1,P)*W[0])%P for s in range(w-1)] for a in range(q)])
    C=rng.integers(0,P,(q,p,w-1)) if mode=='root' else np.zeros((q,p,w-1),dtype=np.int64)
    L=np.zeros((q*(w-1)+p*w,k),dtype=np.int64)
    if mode=='root':
        L[q*(w-1):]=rng.integers(0,P,(p*w,k))
        expected=min(k*w,p*min(q,w-1))
    else:
        m=min(p,w-1,k); expected=min(k*w,q*m)
        for a in range(q):
            for j in range(min(p,w-1)):C[a,j,j]=1
        for i,(a,j) in enumerate(( (a,j) for a in range(q) for j in range(m) )):
            if i>=expected:break
            L[a*(w-1)+j,i%k]=1
    R=np.einsum('aps,asw->apw',C,N)%P
    M=-R*l[:,None,:]%P
    F=np.zeros((q,d,w),dtype=np.int64)
    for a in range(q):F[a,a]=l[a];F[a,q:]=-M[a]
    X=[];V=[]
    for a,s in product(range(q),range(w-1)):X.append(A[a]);V.append(N[a,s])
    for j,i in product(range(p),range(w)):
        x=A[q+j].copy();x[:q]=-R[:,j,i];X.append(x);V.append(W[i])
    X=np.array(X)%P;V=np.array(V)%P
    t=len(X); B=(X[:,:,None]*V[:,None,:]).reshape(t,d*w)%P
    assert t==d*w-q and rank(B,P)==t
    assert not np.any(B@F.reshape(q,-1).T%P)
    E=np.einsum('adw,w->ad',F,y)%P
    assert rank(E,P)==q and not np.any(E[:,q:])
    # Normalize evaluation by imposing F'_alpha(e_beta,y)=0 for all beta<q.
    Q=np.vstack((B,np.array([np.outer(A[a],y).ravel() for a in range(q)])))
    Qi=inv(Q,P)
    EV=np.einsum('adw,td->taw',F,X)%P
    RHS=(EV[:,:,:,None]*L[:,None,None,:]).reshape(t,q*w*k)%P
    J=(Qi@np.vstack((RHS,np.zeros((q,q*w*k),dtype=np.int64)))%P).reshape(d,w,q,w,k)
    diff=np.einsum('w,pwail->apil',y,J[q:])%P
    # Independent explicit interpolation via known representation of e_j tensor y.
    rep=np.zeros((p,t),dtype=np.int64)
    for j in range(p):
        rep[j,:q*(w-1)]=C[:,j,:].ravel();rep[j,q*(w-1)+j*w:q*(w-1)+(j+1)*w]=1
    target=np.array([np.outer(A[q+j],y).ravel() for j in range(p)])
    assert not np.any((rep@B-target)%P)
    diff2=np.einsum('pt,taw,tl->apwl',rep,EV,L,optimize=True)%P
    assert np.array_equal(diff,diff2)
    assert rank(diff.reshape(q*p,w*k),P)==expected,(q,p,w,k,mode,P,expected)
    return expected

if __name__=='__main__':
    n=0
    for P in (1009,1013):
        for q,p,w,k in product((1,2,3,5,8),(1,2,4,7),(2,3,5,8),(1,2,4)):
            # Vandermonde rows need nonzero value at y; choose another field if exceptional.
            if any(sum(pow(i+1,j,P) for j in range(w))%P==0 for i in range(q)):continue
            for mode in ('root','shared'):
                r=chart(q,p,w,k,P,mode);n+=1
        print('field',P,'cumulative literal derivative checks',n,flush=True)
    # arithmetic bridge to actual critical forms
    count=0
    for s in range(2,502):
        d=4*s;b=d;t=d*d-2*d-2;h=4;n0=2*d+2;k,q=divmod(n0,d);w=b-k;p=d-q
        assert (k,q,w,p)==(2,2,d-2,d-2)
        assert k*w==q*p and k*(w-1)<q*p and k<p
        for l in (0,1,7,1000):
            g=d-2+(d+1)*l;a=d*g;c=t*(d-2+d*l)//2;r=g*t;E=(g-1)*t;u=c-t
            assert b<=a<=c<=(b-1)*(a-1)
            assert a*b*c==r*(a+b+c-2) and t*h+n0*u==d*E
            count+=1
    print('arithmetic controls',count,'all passed')
