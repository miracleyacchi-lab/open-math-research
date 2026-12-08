"""Finite binary shear: literal and reduced matrices from identical factors."""
from verify import np,njit,rank
@njit
def rref(M,p):
    M=M.copy()%p;h,w=M.shape;r=0;piv=np.empty(min(h,w),np.int64)
    for j in range(w):
        if r==h:break
        k=r
        while k<h and M[k,j]==0:k+=1
        if k==h:continue
        if k!=r:
            tmp=M[r].copy();M[r]=M[k];M[k]=tmp
        z=M[r,j];d=1;e=p-2
        while e:
            if e%2:d=d*z%p
            z=z*z%p;e//=2
        for l in range(j,w):M[r,l]=M[r,l]*d%p
        for k in range(h):
            if k==r:continue
            z=M[k,j]
            if z:
                for l in range(j,w):M[k,l]=(M[k,l]-z*M[r,l])%p
        piv[r]=j;r+=1
    return M,piv[:r]
def null(M,p):
    R,piv=rref(M,p);free=np.setdiff1d(np.arange(M.shape[1]),piv);N=np.zeros((M.shape[1],len(free)),np.int64)
    N[free,np.arange(len(free))]=1;N[piv,:]=-R[:len(piv),free]%p;assert not np.any(M@N%p);return N
def right(M,p):
    _,piv=rref(M,p);n=M.shape[0];assert len(piv)==n
    R,_=rref(np.column_stack((M[:,piv],np.eye(n,dtype=np.int64))),p);L=np.zeros((M.shape[1],n),np.int64)
    L[piv]=R[:,n:];assert np.array_equal(M@L%p,np.eye(n,dtype=np.int64));return L

def mats(X,W):
    r,a=X.shape;m=W.shape[1];sj,sk=np.triu_indices(m);aj,ak=np.triu_indices(m,1)
    A=np.eye(a,dtype=np.int64);B=np.eye(m,dtype=np.int64);S=[];K=[]
    for x,w in zip(X,W):
        S.extend(np.outer(v,w[sj]*w[sk]).ravel() for v in A)
        S.extend(np.outer(x,v[sj]*w[sk]+w[sj]*v[sk]).ravel() for v in B[1:])
        K.extend(np.outer(x,v[aj]*w[ak]-w[aj]*v[ak]).ravel() for v in B[1:])
    return np.array(S).T,np.array(K).T

def literal(X,W,t,h,lam):
    r,a=X.shape;m=W.shape[1];Z=W.copy();Z[:t,:h]*=lam
    A=np.eye(a,dtype=np.int64);B=np.eye(m,dtype=np.int64);cols=[]
    for x,y,z in zip(X,W,Z):
        cols.extend(np.einsum('i,j,k->ijk',u,y,z).ravel() for u in A)
        cols.extend(np.einsum('i,j,k->ijk',x,v,z).ravel() for v in B[1:])
        cols.extend(np.einsum('i,j,k->ijk',x,y,v).ravel() for v in B[1:])
    return np.array(cols).T

def checks(a,m,primes=(1009,1013),duplicate=False):
    D=a+2*m-2;r=(a*m*m+D-1)//D;t=r//2;h=m//2;d=a+m-1;kw=m-1
    rng=np.random.default_rng(2026120906+100*a+m);X=rng.integers(1,997,(r,a));W=rng.integers(1,997,(r,m));
    if duplicate:X[t]=X[0]
    S,K=mats(X,W)
    sj,sk=np.triu_indices(m);aj,ak=np.triu_indices(m,1);E=np.tile((sj<h)&(sk>=h),a);F=np.tile((aj<h)&(ak>=h),a)
    P=np.tile(sk<h,a)[~E];Q=np.tile(ak<h,a)[~F]
    D1,D2=S[~E,:t*d],S[~E,t*d:];E1,E2=S[E,:t*d],S[E,t*d:];K1,K2=K[~F,:],K[F,:];nd=K1.shape[0];ne=E1.shape[0];ns=D1.shape[0]
    for prime in primes:
        R1,R2=right(E1,prime),right(E2,prime);N1,N2=null(E1,prime),null(E2,prime);B1=D1@N1%prime;B2=D2@N2%prime;F1=D1@R1%prime;F2=D2@R2%prime
        CeI=np.zeros_like(K2);CeI[:,:t*kw]=K2[:,:t*kw];CeJ=K2-CeI
        for lam in (-1,2):
            alpha=(1+lam)*pow(2,-1,prime)%prime;L=np.where(P,lam,1)[:,None];Ld=np.where(Q,lam,1)[:,None]
            A1=np.column_stack((Ld*K1[:,:t*kw],K1[:,t*kw:]))%prime
            Z=null(A1,prime);rd=A1.shape[1]-Z.shape[1];assert rd==nd
            G=(-L*(F1@(alpha*CeI+CeJ)%prime)+F2@(lam*CeI+alpha*CeJ))%prime
            B=np.column_stack((L*B1,B2));GZ=G@Z%prime
            residual=rank(np.column_stack((B,GZ)),prime);pred=2*ne+rd+residual
            actual=rank(literal(X,W,t,h,lam),prime) if a<=11 else None
            if actual is not None:assert actual==pred
            print('SHEAR',a,m,prime,'duplicate',duplicate,'lambda',lam,'diag_skew',rd,'residual',residual,'/',ns,'predicted',pred,'/',a*m*m,'literal',actual,flush=True)
if __name__=='__main__':
    import sys
    if len(sys.argv)>1:checks(int(sys.argv[1]),int(sys.argv[2]),(int(sys.argv[3]),) if len(sys.argv)>3 else (1009,1013),len(sys.argv)>4 and sys.argv[4]=="dup")
    else:
        for a,m in ((9,9),(11,12),(15,15)):checks(a,m)
