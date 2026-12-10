# Compact transcription of actual reduced checks; optional full jet is expensive.
import numpy as np
from numba import njit
@njit
def echelon(M,p,reduce=False):
    M=M.copy()%p; nr,nc=M.shape;k=0;piv=np.empty(min(nr,nc),dtype=np.int64)
    for j in range(nc):
        i=k
        while i<nr and M[i,j]==0:i+=1
        if i==nr:continue
        if i!=k:
            for l in range(nc):M[k,l],M[i,l]=M[i,l],M[k,l]
        x=1;y=0;a=M[k,j];b=p
        while b:q=a//b;a,b=b,a-q*b;x,y=y,x-q*y
        for l in range(j,nc):M[k,l]=M[k,l]*(x%p)%p
        for i in range(0 if reduce else k+1,nr):
            if i==k:continue
            z=M[i,j]
            if z:
                for l in range(j,nc):M[i,l]=(M[i,l]-z*M[k,l])%p
        piv[k]=j;k+=1
        if k==nr:break
    return M,piv[:k],k
def rank(M,p):return echelon(M,p)[2]
def inv(M,p):
    n=M.shape[0];R,piv,k=echelon(np.hstack((M,np.eye(n,dtype=np.int64))),p,True)
    assert np.array_equal(piv[:n],np.arange(n))
    return R[:,n:]
def nullspace(M,p):
    R,piv,k=echelon(M,p,True);nc=M.shape[1];free=[i for i in range(nc) if i not in set(piv)];B=np.zeros((nc,len(free)),dtype=np.int64)
    for j,i in enumerate(free):B[i,j]=1;B[piv,j]=-R[:k,i]%p
    return B
def mp(A,B,p):return A@B%p
def evalarray(x,weights,sizes,left,p):
    cols=[];offsets=[]
    for i,s in enumerate(sizes):
        offsets.append(len(cols))
        for e in range(-1,3*s+(1 if left else 0)):
            z=np.array([pow(int(t),e,p) for t in x],dtype=np.int64)
            cols.append(weights[:,i]*z%p)
    return np.array(cols).T,offsets
def setup(b,c,S,P0,full=False):
    p0=P0;r=(3*b*c+b+c)//(b+c+1);p=r-b;q=r-c;u=2*b-r;v=2*c-r;k=p-u;l=v-q
    d,h=divmod(u,k);d2,j=divmod(q,l);assert d==d2 and d>=1
    H=k-h;J=l-j;ls=[d+1]*h+[d]*H;rs=[d+1]*j+[d]*J
    rng=np.random.default_rng(2026121109+1009*b+101*c)
    x=np.arange(1,r+1,dtype=np.int64);poles=np.arange(r+1,r+1+S,dtype=np.int64)
    alpha=rng.integers(1,1000,(r,k),dtype=np.int64);beta=rng.integers(1,1000,(r,l),dtype=np.int64)
    EL,lo=evalarray(x,alpha,ls,True,p0);ER,ro=evalarray(x,beta,rs,False,p0)
    IL=inv(EL,p0);IR=inv(ER,p0)
    aidx=[[o+3*a+1 for a in range(s)] for o,s in zip(lo,ls)]
    lidx=[[o+3*a for a in range(s+1)] for o,s in zip(lo,ls)]
    fidx=[o+3*s+1 for o,s in zip(lo,ls)]
    qidx=[[o+3*a+1 for a in range(t)] for o,t in zip(ro,rs)]
    bidx=[[o+3*a for a in range(t+1)] for o,t in zip(ro,rs)]
    flat=lambda xs:[a for b in xs for a in b]
    A=EL[:,flat(aidx)];Q=ER[:,flat(qidx)].T;B=IR.T[:,flat(bidx)]
    F=np.zeros((p,r),dtype=np.int64);F[np.arange(p),flat(lidx)]=1;F[:,fidx]=rng.integers(1,1000,(p,k),dtype=np.int64);P=mp(F,IL,p0)
    assert not np.any(mp(P,A,p0)) and not np.any(mp(P*x,A,p0))
    assert not np.any(mp(Q,B,p0)) and not np.any(mp(Q*x,B,p0))
    assert rank(np.vstack((P,P*x)),p0)==2*p and rank(np.vstack((Q,Q*x)),p0)==2*q
    ast=np.cumsum([0]+ls[:-1]);pst=np.cumsum([0]+[s+1 for s in ls[:-1]])
    qst=np.cumsum([0]+rs[:-1]);bst=np.cumsum([0]+[s+1 for s in rs[:-1]])
    Left=[];Right=[];const=[];Ms=[];Ns=[];base=[]
    for e in (-1,2):
        xx=np.array([pow(int(t),e,p0) for t in x],dtype=np.int64);LL=mp(P*xx,A,p0);RR=mp(Q*xx,B,p0)
        l0=np.zeros_like(LL);r0=np.zeros_like(RR)
        for i,s in enumerate(ls):
            for a in range(s):l0[pst[i]+a+(e==2),ast[i]+a]=1
        for i,t in enumerate(rs):
            for a in range(t):r0[qst[i]+a,bst[i]+a+(e==2)]=1
        assert np.array_equal(LL,l0) and np.array_equal(RR,r0)
        if full:base.append(np.kron(LL,RR)%p0)
    for lam in poles:
        dl=np.array([pow(int(t-lam),-1,p0) for t in x],dtype=np.int64)
        L=mp(P*dl,A,p0);R=mp(Q*dl,B,p0);Left.append(L);Right.append(R)
        co=np.array([(-1)**i*pow(int(lam),3*(d-i),p0) for i in range(d+1)],dtype=np.int64)%p0
        W=mp(IL,dl[:,None]*A[:,ast[:h]]%p0,p0)[fidx,:]
        const.append(np.kron(co[:,None],W).reshape((d+1)*k,h).T%p0)
        M=np.zeros((H,h),dtype=np.int64);N=np.zeros((j,J),dtype=np.int64)
        for i in range(d+1):
            M=(M+co[i]*L[np.ix_(pst[h:]+i,ast[:h])])%p0
            N=(N+co[i]*R[np.ix_(qst[:j],bst[j:]+i)])%p0
            assert np.array_equal(L[np.ix_(np.arange(pst[h],p),ast[:h]+i)],L[np.ix_(np.arange(pst[h],p),ast[:h])]*pow(int(lam),3*i,p0)%p0)
            assert np.array_equal(R[np.ix_(qst[:j]+i,np.arange(bst[j],v))],R[np.ix_(qst[:j],np.arange(bst[j],v))]*pow(int(lam),3*i,p0)%p0)
        Ms.append(M);Ns.append(N)
    assert rank(np.vstack(const),p0)==S*h
    T=sum(np.kron(M,N) for M,N in zip(Ms,Ns))%p0
    Ed=np.zeros((r,J),dtype=np.int64)
    for a in range(d+1):
        coef=np.array([(-1)**a*pow(int(t),3*(d-a),p0) for t in x],dtype=np.int64)
        Ed=(Ed+B[:,bst[j:]+a]*coef[:,None])%p0
    diag=(alpha[:,:h,None]*Ed[:,None,:]).reshape(r,h*J)%p0
    for hh,ll in [(0,0),(h//2,J//2),(h-1,J-1)]:
        X=np.zeros((u,v),dtype=np.int64)
        for a in range(d+1):X[ast[hh]+a,bst[j+ll]+d-a]=(-1)**(d-a)%p0
        Y=sum(mp(mp(L,X,p0),R.T,p0) for L,R in zip(Left,Right))%p0
        C=sum((-1)**i*Y[np.ix_(pst[h:]+i,qst[:j]+d-i)] for i in range(d+1))%p0
        assert np.array_equal(C.ravel(),T[:,hh*J+ll])
        assert np.array_equal(np.sum(mp(A,X,p0)*B,axis=1)%p0,diag[:,hh*J+ll])
    rk=rank(T,p0);rd=rank(np.vstack((T,diag)),p0)
    print((b,c,r,d,h,H,j,J,S),p0,'left',S*h,'transfer',rk,'/',H*j,'combined',rd,'/',h*J,flush=True);assert rd==h*J
    if full:
        cross=(sum(base)+sum(np.kron(L,R) for L,R in zip(Left,Right)))%p0
        diag0=(A[:,:,None]*B[:,None,:]).reshape(r,u*v)%p0
        rr=rank(np.vstack((cross,diag0)),p0);print('full jet',rr,'/',u*v);assert rr==u*v
if __name__=='__main__':
    for b,c,S in [(93,114,4),(103,127,4),(118,144,4),(208,236,6),(255,282,3),(279,340,4),(129,159,9),(260,319,9)]:
        for p in (1013,1019):setup(b,c,S,p)
