"""All clusters of the smallest perfect family, exact projected gauge certificate.
Not a literal 34496-row Jacobian evaluation; rank-open proof is in THEOREM.md.
"""
import numpy as np
from base import rank,null
from math import ceil

def params(m):
    assert m>=5 and m%4==1
    a=2*m+4;b=(2*m+1)*(m+3)//2;c=b+m+7;r=(2*m+1)*c//2;s=a+b-2;U=m*(m-1);V=m*(m+1);x=s//2
    assert c%2==0 and s%2==0 and r*(s+c)==a*b*c and a<=b<=c<=(a-1)*(b-1)
    assert (a-m)*(b-m)-(r-m)==U+x
    assert (a-m-1)*(b-m-1)-(r-m-1)==V-x>0
    assert b>=4*m+2 and r>=4*m+2 and a-m-1>=m+1
    Q=b-2*m-1
    assert V<=Q and x<=Q-m and V-x<=Q-m-1 and x>2*m
    return a,b,c,r,U,V,x

def go(p,seed):
    m=5;a,b,c,r,U,V,x=params(m);rng=np.random.default_rng(seed);L=c//2
    for attempt in range(1,6):
        X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
        pair=np.einsum('ia,ib->iab',X,Y).reshape(r,a*b)%p
        if rank(pair,p)!=r:continue
        groups=[]
        for g in range(L):
            start=g*(2*m+1);groups.append((list(range(start,start+m)),list(range(start+m,start+2*m+1))))
        W=[];ok=True
        for g,(small,big) in enumerate(groups):
            ws=[]
            for T,d in [(small,U+x),(big,V-x)]:
                AX=null(X[T],p);BY=null(Y[T],p)
                if AX.shape[1]!=a-len(T) or BY.shape[1]!=b-len(T):ok=False;break
                QX=X@AX%p;QY=Y@BY%p
                Z=null(np.einsum('ia,ib->iab',QX,QY).reshape(r,-1),p)
                if Z.shape[1]!=d:ok=False;break
                Wt=np.column_stack([(AX@Z[:,j].reshape(AX.shape[1],BY.shape[1])@BY.T%p).ravel() for j in range(d)])
                ws.append(Wt)
            if not ok:break
            W.append(ws)
        if not ok:continue
        def cross(T):return np.array([np.outer(X[i],Y[j]).ravel() for i in T for j in T if i!=j],dtype=np.int64)
        ranks=[]
        for g in range(L):
            pure,mixed=groups[(g+1)%L];P=cross(pure);M=cross(mixed);Ws,Wb=W[g]
            A=P@Ws%p;B=M@Ws%p;C=M@Wb%p
            if rank(A,p)!=U:ok=False;break
            K=null(A,p);R=np.hstack([B@K%p,C]);rr=rank(R,p)
            direct=np.block([[A,np.zeros((U,V-x),dtype=np.int64)],[B,C]])
            rd=rank(direct,p)
            if rr!=V or rd!=U+V:ok=False;break
            ranks.append((rr,rd))
        if ok:break
    else:raise AssertionError('no certificate')
    assert len(ranks)==L
    deficit=L*(U+V);initial=a*b*c-deficit
    print(dict(p=p,a=a,b=b,c=c,r=r,attempt=attempt,clusters=L,all_residual_ranks=[x[0] for x in ranks],all_cluster_ranks=[x[1] for x in ranks],initial_rank=initial,first_variation_rank=deficit,full_rank=a*b*c),flush=True)
if __name__=='__main__':
    for m in range(5,40006,4):params(m)
    print('ALL_FAMILY_ARITHMETIC_CHECKS_PASSED',len(range(5,40006,4)),flush=True)
    for p in (1009,1013):go(p,20261203+p)
    print('ALL_GLOBAL_CLUSTER_CERTIFICATES_PASSED',56,flush=True)
