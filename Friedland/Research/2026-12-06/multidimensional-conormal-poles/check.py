"""Exact GF(p) audit of actual matrix conormal packing with one incomplete row."""
from collections import Counter
import numpy as np
from numba import njit
@njit(cache=True)
def inv(a,p):
    z=1;k=p-2
    while k:
        if k%2:z=z*a%p
        a=a*a%p;k//=2
    return z
@njit(cache=True)
def elim(A,p):
    A=A.copy()%p;m,n=A.shape;k=0
    piv=np.empty(min(m,n),np.int64)
    for j in range(n):
        i=k
        while i<m and not A[i,j]:i+=1
        if i==m:continue
        if i!=k:
            temp=A[k].copy();A[k]=A[i];A[i]=temp
        a=inv(A[k,j],p)
        for c in range(j,n):A[k,c]=A[k,c]*a%p
        for i in range(m):
            if i==k:continue
            a=A[i,j]
            if a:
                for c in range(j,n):A[i,c]=(A[i,c]-a*A[k,c])%p
        piv[k]=j;k+=1
        if k==m:break
    return A,piv[:k]
def rank(A,p):
    A=np.ascontiguousarray(A,dtype=np.int64)
    if min(A.shape)==0:return 0
    return len(elim(A,p)[1])
def null(A,p):
    A=np.ascontiguousarray(A,dtype=np.int64);R,I=elim(A,p);n=A.shape[1];J=np.setdiff1d(np.arange(n),I)
    K=np.zeros((len(J),n),np.int64);K[np.arange(len(J)),J]=1
    if len(I):K[:,I]=-R[:len(I),J].T%p
    return K
def inverse(A,p):
    n=A.shape[0];R,I=elim(np.hstack([A,np.eye(n,dtype=np.int64)]),p)
    assert np.array_equal(I,np.arange(n))
    return R[:,n:]
def ev(t,u,p):return np.array([pow(int(t),k,p) for k in range(u)],np.int64)
def pp(roots,u,p):
    a=np.array([1],np.int64)
    for t in roots:a=np.convolve(a,np.array([-int(t),1],np.int64))%p
    return np.pad(a,(0,u-len(a)))
def shift(a,i,u):return np.pad(a[:u-i],(i,0))
def generate(u,v,d,l,p,rng):
    m=v-1;I=list(range(1,l+1));free=list(range(l+1,m))
    assert len(free)>=l*(d-1)-d and 2<=d<=u-1 and l>=3
    tvals=rng.choice(p,m+d,replace=False);t=tvals[:m];aux=tvals[m:]
    E=np.array([ev(a,u,p) for a in aux]);ell=np.array([ev(a,u,p) for a in t]);D=[];AA=[];ys=[]
    y0=np.array([shift(pp(aux,u,p),j,u) for j in range(u-d)])
    bas0=np.vstack([y0,np.eye(u,dtype=np.int64)[:d]])
    D0=bas0.T@np.diag(np.r_[np.arange(1,u-d+1),np.zeros(d,dtype=np.int64)])@inverse(bas0.T,p)%p
    D.append(D0);AA.append(np.zeros((u,u),np.int64));ys.append(y0)
    delta=int(rng.integers(1,p))
    for i in range(1,m):
        root=pp([t[i]],u,p)
        if i in I:
            succ=I[(I.index(i)+1)%l]
            Y=np.array([pp([t[i],(t[succ]-delta)%p],u,p),root]+[shift(root,j,u) for j in range(2,u-1)])
        else:
            base=np.array([shift(root,j,u) for j in range(u-1)])
            for _ in range(10):
                R=rng.integers(0,p,(u-1,u-1),dtype=np.int64)
                if rank(R,p)==u-1:break
            else:raise RuntimeError('singular basis')
            Y=R@base%p
        B=np.vstack([Y,np.eye(u,dtype=np.int64)[0]]).T;Bi=inverse(B,p)
        D.append(B@np.diag(np.r_[np.arange(1,u),0])@Bi%p)
        a=np.zeros(u,np.int64) if i in I else np.r_[rng.integers(0,p,u-1),0]
        AA.append(B@np.diag(a)@Bi%p);ys.append(Y)
    hd=u+d+m-1
    H=np.zeros((hd,v,u),np.int64);H[:u,m,:]=np.eye(u,dtype=np.int64)
    H[:u,0,:]=-D0%p;H[u:u+d,0,:]=E
    for k in range(1,m):
        H[:,k,:]=(-H[:,m,:]@D[k]-H[:,0,:]@AA[k])%p
        H[u+d+k-1,k,:]=ell[k]
    XX=[];YY=[];anchorids=[]
    for k in range(m):
        for j,y in enumerate(ys[k]):
            x=np.zeros(v,np.int64);x[k]=1;x[m]=j+1
            if k and k not in I:
                z=AA[k]@y%p;loc=int(np.flatnonzero(y)[0]);x[0]=z[loc]*pow(int(y[loc]),-1,p)%p
                assert np.array_equal(z,x[0]*y%p)
            if k in I and j==0:anchorids.append(len(XX))
            XX.append(x);YY.append(y)
    XX=np.array(XX);YY=np.array(YY)
    assert len(XX)==(u-1)*(v-1)+1-d
    # Each radial is checked against the entire parametrized annihilator.
    for x,y in zip(XX,YY):assert not np.any((x@H)@y%p)
    Ks=[];Gs=[];Fs=[]
    for idx in anchorids:
        x,y=XX[idx],YY[idx];C=np.vstack([(H@y).T,(x@H).T])%p;K=null(C,p)
        if len(K)!=d:return None
        G=null(np.vstack([C,np.eye(hd,dtype=np.int64)[:u]]),p)
        if len(G)!=d-1:return None
        assert not np.any(G[:,u+d:u+d+l])
        Fs.append(K[np.flatnonzero(np.any(K[:,:u],axis=1))[0]]);Gs.extend(G);Ks.extend(K)
    if rank(np.array(Fs)[:,u+d:u+d+l],p)!=l:return None
    if rank(np.array(Gs),p)!=l*(d-1):return None
    assert rank(np.array(Ks),p)==l*d
    return XX,YY,H,np.array(Ks),anchorids

def grouped(n,u,v,XX,YY,p):
    r=len(XX);t=r-n;assert 0<t<n
    E=np.array([np.outer(x,y).ravel() for x,y in zip(XX,YY)])%p
    H=null(E,p).reshape(-1,v,u);assert len(H)==u*v-r
    K=[null(np.vstack([(H@YY[i]).T,(XX[i]@H).T])%p,p) for i in range(n)]
    d=len(K[0]);assert all(len(z)==d for z in K)
    M=np.zeros((n*d,t*(u+v)),np.int64)
    for h in range(n):
        a=h%t;F=(K[h]@H.reshape(len(H),-1)%p).reshape(d,v,u)
        M[h*d:(h+1)*d,a*(u+v):(a+1)*(u+v)]=np.hstack([F@YY[n+a],XX[n+a]@F])%p
    return rank(M,p),n*d

def scan():
    C=Counter();examples=[]
    for u in range(3,31):
      for v in range(u,151):
       S=u+v-2
       for d in range(2,u):
        r=(u-1)*(v-1)+1-d
        lo=max(1,(r*d+S+d-1)//(S+d));hi=min((r+S+r*d-1)//(S+d+1),(r-1)//2,r-v)
        for t in range(lo,hi+1):
         n=r-t
         if not v<=n<=(u-1)*(v-1):continue
         assert (n*u*v+n+S-1)//(n+S)==r
         l=(n+t-1)//t+1
         old=l<=u and (l-1)*d<=S
         new=l>=3 and (l-1)*d<=v-2
         cross=(n-t)*d<=2*t and u>=5 and d<=S-2
         C['eligible']+=1;C['old_sharp']+=old;C['new_poles']+=new;C['new_not_sharp']+=new and not old;C['new_not_sharp_or_cross']+=new and not(old or cross)
         if new and not old and len(examples)<12:examples.append((u,v,n,r,t,d,l))
    print('arithmetic',dict(C),flush=True);print('first examples',examples,flush=True)
    return examples
if __name__=='__main__':
    examples=scan()
    cases=[(3,8,2,4),(4,12,2,5),(4,14,3,5),(5,20,4,5),(5,20,3,7),(6,26,2,12),(6,26,5,5),(7,45,4,11),(8,60,7,9),(10,80,8,10)]
    for p in (10007,10009):
        rng=np.random.default_rng(20261207+p);cnt=Counter()
        for case in cases:
            for j in range(10):
                Z=generate(*case,p,rng)
                if Z is not None:break
                cnt['rejected_specializations']+=1
            else:raise RuntimeError(('no witness',p,case))
            XX,YY,H,K,ids=Z;u,v,d,l=case
            cnt['constructive_cases']+=1;cnt['anchors']+=l;cnt['above_min_axis']+=l>u
            if u*v<=180:
                rad=np.array([np.outer(x,y).ravel() for x,y in zip(XX,YY)])
                assert rank(rad,p)==len(rad)
                Ks=[]
                for i in ids:
                    rows=np.vstack([rad,np.array([np.outer(e,YY[i]).ravel() for e in np.eye(v,dtype=np.int64)]),np.array([np.outer(XX[i],e).ravel() for e in np.eye(u,dtype=np.int64)])])
                    Z0=null(rows,p);assert len(Z0)==d;Ks.extend(Z0)
                assert rank(np.array(Ks),p)==l*d;cnt['literal_matrix_cases']+=1
            print('constructive',p,case,'rank',l*d,'attempt',j+1,flush=True)
        for u,v,n,r,t,d,l in examples[:3]:
            XX=rng.integers(0,p,(r,v),dtype=np.int64);YY=rng.integers(0,p,(r,u),dtype=np.int64)
            a,b=grouped(n,u,v,XX,YY,p);assert a==b;cnt['original_grouped_residual_full']+=1
            print('grouped actual',p,(u,v,n),r,a,b,flush=True)
        print('total',p,dict(cnt),flush=True)
