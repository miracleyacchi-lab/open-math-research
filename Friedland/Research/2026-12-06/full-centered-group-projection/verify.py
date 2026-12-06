"""Exact modular audit of full centered group projection in paired t=d=1 family.
The selected cluster has m=2*ceil(q/2) rows. Outside probes except base
are scaled by L. Internal factors are diagonal patterns plus eps perturbations.
No independent assignment of actual row pencils is used.
"""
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
def rref(A,p):
    A=A.copy()%p;m,n=A.shape;k=0
    piv=np.empty(min(m,n),np.int64)
    for j in range(n):
        i=k
        while i<m and not A[i,j]:i+=1
        if i==m:continue
        if i!=k:
            z=A[k].copy();A[k]=A[i];A[i]=z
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

def null(A,p):
    R,I=rref(np.ascontiguousarray(A,dtype=np.int64),p);n=A.shape[1]
    J=np.setdiff1d(np.arange(n),I);Z=np.zeros((len(J),n),np.int64)
    Z[np.arange(len(J)),J]=1
    if len(I):Z[:,I]=-R[:len(I),J].T%p
    return Z

def rank(A,p):return len(rref(np.ascontiguousarray(A,dtype=np.int64),p)[1])

def arithmetic():
    C=Counter();byq=Counter();cases=[]
    for q in range(2,61):
        pool=[]
        for A in range(1,2*q):
            for B in range(A,(4*q*q-5*q+2)//A+1):
                if (A*B-2)%q:continue
                u=2*q+A;v=2*q+B;S=u+v-2;n=A+B+2+(A*B-2)//q
                if not v<=n<=min(S-1,(u-1)*(v-1)):continue
                r=n*q+1;assert (n*u*v+n+S-1)//(n+S)==r
                U,V=q+A,q+B
                assert U*V==q*q+q*(n-2)+2
                assert A+B>=2*q
                rho=min(U,2*V,A+2*B)+min(V,2*U,B+2*A)
                old=rho>n-2;new=rho>n-2*q+2
                assert not old or new
                C['formats']+=1;C['old_conditional']+=old;C['new_conditional']+=new
                C['additional_conditional']+=new and not old
                C['full_residual_derivative']+=rho==U+V
                if q>=3:
                    m=q+(q%2);ell=2+(n%2)
                    assert B>=3 and m<=A+B-2 and n-ell>=m
                    if q<=10:pool.append((q,u,v,n))
                if new and not old:byq[q]+=1
        if 3<=q<=8:
            for parity in (0,1):
                P=[x for x in pool if x[-1]%2==parity]
                if P:cases.append(min(P,key=lambda x:((x[1]-q)*(x[2]-q),x[-1],x)))
    print('arithmetic q=2..60',dict(C),flush=True)
    print('cases',cases,flush=True)
    return cases

class Span:
    def __init__(self,D,p):self.p=p;self.D=D;self.rows={}
    def add(self,a):
        a=a.copy().ravel()%self.p
        for j,v in sorted(self.rows.items()):
            if a[j]:a=(a-a[j]*v)%self.p
        I=np.flatnonzero(a)
        if not len(I):return False
        j=int(I[0]);self.rows[j]=a*pow(int(a[j]),-1,self.p)%self.p
        return True

def construct(q,u,v,n,p,rng):
    U,V=u-q,v-q;A,B=U-q,V-q;m=q+(q%2);ell=2+(n%2)
    H=list(range(ell,ell+m));outer=[h for h in range(n) if h not in H and h!=0]
    a=min(A-1,m-2);b=m-2-a;assert b<=B-3
    eb=np.eye(U,dtype=np.int64);ec=np.eye(V,dtype=np.int64)
    bb=q+a;cc=q+b;z1=cc+1;z2=cc+2
    P=np.zeros((U,V),np.int64);Q=P.copy()
    P[bb,z1]=1;P[1:q,cc]=1;Q[bb,1:q]=1;Q[1:q,z2]=1
    assert rank(np.array([P[bb],Q[bb],P[1],Q[1]]),p)==4
    W=Span(U*V,p)
    for j in range(q):
        for k in range(q):assert W.add(np.outer(eb[j],ec[k]))
        for k in range(a):assert W.add(np.outer(eb[q+k],ec[j]))
        for k in range(b):assert W.add(np.outer(eb[j],ec[q+k]))
    assert len(W.rows)==q*q+q*(m-2)
    baseB=eb[:q].copy();baseC=np.repeat(ec[z1][None,:],q,axis=0);baseB[0]=eb[bb];baseC[0]=ec[cc]
    for j in range(q):
        assert baseB[j]@P@baseC[j]%p==0 and baseB[j]@Q@baseC[j]%p==0
        assert W.add(np.outer(baseB[j],baseC[j]))
    B0=np.zeros((q,n,U),np.int64);C0=np.zeros((q,n,V),np.int64)
    B0[:,0]=baseB;C0[:,0]=baseC
    for h in outer:
        for j in range(q):
            for trial in range(100):
                x=rng.integers(0,p,U,dtype=np.int64)
                Z=null(np.array([x@P%p,x@Q%p]),p)
                y=rng.integers(0,p,len(Z),dtype=np.int64)@Z%p
                if W.add(np.outer(x,y)):
                    B0[j,h]=x;C0[j,h]=y;break
            else:raise RuntimeError('common-zero probe failed')
    assert len(W.rows)==U*V-2
    # Generic scalar patterns with each column of the pattern matrix distinct across the rows.
    for trial in range(100):
        ss=np.array([rng.choice(p,m,replace=False) for _ in range(q)],np.int64)
        ts=np.array([rng.choice(p,m,replace=False) for _ in range(q)],np.int64)
        if np.any(ss[1:]==1):continue
        if rank(np.column_stack([np.ones(q,np.int64),ss[1:,:q].T]),p)!=q:continue
        if rank(np.column_stack([np.ones(q,np.int64),ts[1:,:q].T]),p)!=q:continue
        # Limit rank and both generic rank-opens on actual anchored base products.
        F=np.array([P,Q]);gg=[];good=True
        # Validate exact row limit, including unscaled base probe shifts.
        for k in range(m):
            w=Span(U*V,p)
            for j in range(q):
                for l in range(q):w.add(np.outer(eb[j],ec[l]))
                for l in range(a):w.add(np.outer(eb[q+l],ec[j]))
                for l in range(b):w.add(np.outer(eb[j],ec[q+l]))
            for h in outer:
                for j in range(q):w.add(np.outer(B0[j,h],C0[j,h]))
            for j in range(q):
                x=baseB[j]-ss[j,k]*eb[j];y=baseC[j]-ts[j,k]*ec[j]
                assert x@P@y%p==0 and x@Q@y%p==0
                w.add(np.outer(x,y))
            if len(w.rows)!=U*V-2:good=False;break
            y=baseB[0]-ss[0,k]*eb[0];z=baseC[0]-ts[0,k]*ec[0]
            E=F@z%p;J=y@F%p
            ga=E@(baseB[1:]-ss[1:,k,None]*eb[1:q]).T%p
            gb=J@(baseC[1:]-ts[1:,k,None]*ec[1:q]).T%p
            gg.append(np.hstack([ga,gb,E,J]))
        if not good:continue
        g=np.vstack(gg)
        if rank(g,p)==2*q and rank(g[:,:2*(q-1)],p)==2*(q-1):break
    else:raise RuntimeError('pattern choice failed')
    # Choose actual perturbation vectors. For each fixed row h, the normalized
    # internal first jets (excluding predecessor) must span S_B⊗f_j + e_j⊗S_C.
    for trial in range(100):
        Wb=rng.integers(0,p,(q,m,a),dtype=np.int64);Wc=rng.integers(0,p,(q,m,b),dtype=np.int64)
        ok=True
        for h in range(m):
            i=h^1
            for j in range(q):
                rows=[]
                for k in range(m):
                    if k in (h,i):continue
                    w=((Wb[j,k]-Wb[j,h])*pow(int((ss[j,k]-ss[j,h])%p),-1,p)-(Wb[j,i]-Wb[j,h])*pow(int((ss[j,i]-ss[j,h])%p),-1,p))%p
                    z=((Wc[j,k]-Wc[j,h])*pow(int((ts[j,k]-ts[j,h])%p),-1,p)-(Wc[j,i]-Wc[j,h])*pow(int((ts[j,i]-ts[j,h])%p),-1,p))%p
                    rows.append(np.r_[w,z])
                if rank(np.array(rows),p)!=m-2:ok=False;break
            if not ok:break
        if ok:break
    else:raise RuntimeError('perturbation choice failed')
    pred=np.arange(n);pred[:ell]=np.roll(np.arange(ell),1)
    for h in range(ell,n,2):pred[h]=h+1;pred[h+1]=h
    for trial,(L,eps) in enumerate(((7,1),(13,2),(29,3),(31,5),(37,7)),1):
        B=B0.copy();C=C0.copy();B[:,outer]=B[:,outer]*L%p;C[:,outer]=C[:,outer]*L%p
        for k,h in enumerate(H):
            B[:,h]=ss[:,k,None]*eb[:q]%p;C[:,h]=ts[:,k,None]*ec[:q]%p
            B[:,h,q:q+a]=eps*Wb[:,k]%p;C[:,h,q:q+b]=eps*Wc[:,k]%p
        gg=[];ok=True
        for h in H:
            i=pred[h]
            cols=[np.outer(B[j,k]-B[j,h],C[j,k]-C[j,h]).ravel() for j in range(q) for k in range(n) if k!=h]
            cols += [np.outer(B[j,i]-B[j,h],C[l,i]-C[l,h]).ravel() for j in range(q) for l in range(q) if j!=l]
            F=null(np.array(cols),p).reshape(-1,U,V)
            if len(F)!=2:ok=False;break
            E=F@(C[0,0]-C[0,h])%p
            J=(B[0,0]-B[0,h])@F%p
            ga=E@(B[1:,0]-B[1:,h]).T%p;gb=J@(C[1:,0]-C[1:,h]).T%p
            gg.append(np.hstack([ga,gb,E,J]))
        if not ok:continue
        g=np.vstack(gg);rr=rank(g,p);rg=rank(g[:,:2*(q-1)],p)
        if rr>=2*q and rg==2*(q-1):return (m,a,b,rr,rg,trial)
    raise RuntimeError('no finite specialization succeeded')

if __name__=='__main__':
    cases=arithmetic()
    for p in (1009,1013):
        rng=np.random.default_rng(20261206+p);count=Counter()
        for case in cases:
            ans=construct(*case,p,rng);print('modular',p,case,ans,flush=True)
            count['configurations']+=1;count['rows']+=ans[0];count['finite_trials']+=ans[-1]
        print('total',p,dict(count),flush=True)
