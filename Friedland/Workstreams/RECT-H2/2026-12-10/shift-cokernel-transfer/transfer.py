"""Exact controls of the x^7 perturbation from shift kernels to cokernels."""
import numpy as np
from check import rref,rank,inv,null,params,bal,ev,detector

def gate(b,c):
    r,p,q,u,v,k,l=params(b,c)
    if k<=0 or l<=0:return None
    d,h=divmod(u,k);e,j=divmod(q,l)
    if d!=e:return None
    K=h*(l-j);m=min(h,k-h);n=min(l-j,j)
    return K-m*n<=r,(d,h,k-h,l-j,j,K,m*n)

def groups(xs):
    return np.cumsum([0]+list(xs),dtype=np.int64)

def control(b,c,prime,full=False,direct=False):
    r,p,q,u,v,k,l=params(b,c);ok,info=gate(b,c);assert ok
    d,h,H,j,J,K,tr=info;S=bal(u,k);T=bal(q,l)
    assert S==[d+1]*h+[d]*H and T==[d+1]*J+[d]*j
    x=np.arange(1,r+1,dtype=np.int64);assert r<prime and prime%3==2
    rng=np.random.default_rng(904561+b*1000+c)
    alpha=rng.integers(0,prime,(r,k),dtype=np.int64);beta=rng.integers(0,prime,(r,l),dtype=np.int64)
    Loffs=groups(S);Poffs=groups([s+1 for s in S]);Roffs=groups(T);Boffs=groups([t+1 for t in T]);
    LL=np.concatenate([alpha[:,i,None]*ev(x,-1,3*s,prime)%prime for i,s in enumerate(S)],axis=1)
    assert LL.shape==(r,r)
    F=np.zeros((p,r),dtype=np.int64);ac=[];o=0
    M=np.zeros((H,h),np.int64);m=min(H,h);M[:m,:m]=np.eye(m,dtype=np.int64)
    for i,s in enumerate(S):
        for a in range(s+1):F[Poffs[i]+a,o+3*a]=1
        ac.extend(o+3*a+1 for a in range(s))
        if i<h:
            for z in range(H):F[Poffs[h+z],o+3*s+1]=M[z,i]
        o+=3*s+2
    P=F@inv(LL,prime)%prime;A=LL[:,ac]
    RR=np.concatenate([beta[:,i,None]*ev(x,-1,3*t-1,prime)%prime for i,t in enumerate(T)],axis=1)
    C=[];Bc=[];o=0
    for t in T:
        C.extend(o+3*a+1 for a in range(t));Bc.extend(o+3*a for a in range(t+1));o+=3*t+1
    Q=RR[:,C].T;B=inv(RR,prime).T[:,Bc]
    assert rank(np.r_[P,P*x],prime)==2*p and rank(np.r_[Q,Q*x],prime)==2*q
    assert not np.any(P@A%prime) and not np.any(P@(x[:,None]*A)%prime)
    assert not np.any(Q@B%prime) and not np.any(Q@(x[:,None]*B)%prime)
    def moment(E,G,z):return E@(ev(x,z,z,prime)*G%prime)%prime
    L1,L2,L3,L4=[moment(P,A,z) for z in [-1,2,3,4]]
    R1,R2,R3,R4=[moment(Q,B,z) for z in [-1,2,3,4]]
    Li=np.zeros((p,u),np.int64);Lj=Li.copy();Ri=np.zeros((q,v),np.int64);Rj=Ri.copy()
    for i,s in enumerate(S):
        Li[Poffs[i]:Poffs[i]+s,Loffs[i]:Loffs[i+1]]=np.eye(s,dtype=np.int64)
        Lj[Poffs[i]+1:Poffs[i+1],Loffs[i]:Loffs[i+1]]=np.eye(s,dtype=np.int64)
    for i,t in enumerate(T):
        Ri[Roffs[i]:Roffs[i+1],Boffs[i]:Boffs[i]+t]=np.eye(t,dtype=np.int64)
        Rj[Roffs[i]:Roffs[i+1],Boffs[i]+1:Boffs[i+1]]=np.eye(t,dtype=np.int64)
        if t>1:assert not np.any(R3[Roffs[i]:Roffs[i+1]-1])
    assert np.array_equal(L1,Li) and np.array_equal(L2,Lj) and np.array_equal(R1,Ri) and np.array_equal(R2,Rj)
    left0=[Poffs[i] for i in range(h,k)];highlast=[Loffs[i+1]-1 for i in range(h)]
    rightlast=[Roffs[i+1]-1 for i in range(J)];lowfirst=[Boffs[i] for i in range(J,l)]
    assert np.array_equal(L3[np.ix_(left0,highlast)],M)
    E=R3[np.ix_(rightlast,lowfirst)];n=rank(E,prime);assert n==min(J,j) and m*n==tr
    # Validate the literal cross-cokernel projection using the actual arms.
    # Test each anti-diagonal basis vector on both added and old cross maps when small.
    if K*(H*J)<=100000:
        for i in range(h):
            rows=Loffs[i]+np.arange(d+1);cols0=np.arange(d,-1,-1);signs=(-1)**cols0
            for jj in range(j):
                cols=Boffs[J+jj]+cols0
                C0=((L1[:,rows]*signs)@R1[:,cols].T+(L2[:,rows]*signs)@R2[:,cols].T)%prime
                assert not np.any(C0)
                C1=((L2[:,rows]*signs)@R4[:,cols].T+(L3[:,rows]*signs)@R3[:,cols].T+(L4[:,rows]*signs)@R2[:,cols].T)%prime
                out=np.zeros((H,J),np.int64)
                for z in range(d+1):
                    lr=np.array(left0)+z;rc=np.array(rightlast)-z
                    out=(out+(-1)**(d-z)*C1[np.ix_(lr,rc)])%prime
                assert np.array_equal(out,(-1)**d*np.outer(M[:,i],E[:,jj])%prime)
    D=detector(x,B,T,d+1,prime);assert D.shape==(r,j) and rank(D,prime)==j
    N=null(E,prime);assert N.shape==(j,j-n)
    parts=[alpha[:,i,None]*(D@N%prime if i<m else D)%prime for i in range(h)]
    resid=np.concatenate(parts,axis=1);assert resid.shape==(r,K-tr)
    dr=rank(resid,prime);assert dr==K-tr
    print('transfer',b,c,r,prime,'d',d,'K',K,'cok',H*J,'transfer',tr,'remaining',K-tr,'diag',dr,flush=True)
    if full:
        def prod(L,R):return np.einsum('ia,jb->ijab',L,R).reshape(p*q,u*v)%prime
        cross=(prod(L1,R1)+prod(L2,R2)+prod(L2,R4)+prod(L3,R3)+prod(L4,R2))%prime
        diag=np.einsum('ia,ib->iab',A,B).reshape(r,u*v)%prime
        rk=rank(np.r_[cross,diag],prime);print('finite eta=1 conic jet',rk,u*v,flush=True)
        assert rk==u*v
    if direct:
        Y=null(P,prime);Z=null(Q,prime);w=np.array([(pow(int(t),5,prime)-pow(int(t),-1,prime)+pow(int(t),7,prime))%prime for t in x],np.int64);X=np.stack([np.ones_like(x),x,(x*x+w)%prime],axis=1)
        cols=[]
        for xx,y,z in zip(X,Y,Z):
            cols.extend(np.einsum('i,j,k->ijk',a,y,z).ravel() for a in np.eye(3,dtype=np.int64));cols.extend(np.einsum('i,j,k->ijk',xx,a,z).ravel() for a in np.eye(b,dtype=np.int64));cols.extend(np.einsum('i,j,k->ijk',xx,y,a).ravel() for a in np.eye(c,dtype=np.int64))
        rk=rank(np.stack(cols,axis=1),prime);print('original epsilon=eta=1',rk,3*b*c,flush=True);assert rk==3*b*c

if __name__=='__main__':
    for b,c in [(10,16),(14,20),(24,35),(45,54),(49,58),(65,77),(120,143),(208,247)]:
        # Selected formats satisfy the analytic gate.
        for p in (1013,1019):control(b,c,p,b<=65,b<=14)
