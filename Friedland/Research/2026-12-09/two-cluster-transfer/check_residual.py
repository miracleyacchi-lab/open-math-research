from check import *
@njit
def rref(M,p):
    M=M.copy()%p; nr,nc=M.shape;j=0; piv=np.empty(min(nr,nc),np.int64)
    for i in range(nc):
        if j==nr:break
        k=j
        while k<nr and M[k,i]==0:k+=1
        if k==nr:continue
        if k!=j:
            tmp=M[j].copy();M[j]=M[k];M[k]=tmp
        z=M[j,i];d=1;e=p-2
        while e:
            if e%2:d=d*z%p
            z=z*z%p;e//=2
        for l in range(i,nc):M[j,l]=M[j,l]*d%p
        for k in range(nr):
            if k==j:continue
            z=M[k,i]
            if z:
                for l in range(i,nc):M[k,l]=(M[k,l]-z*M[j,l])%p
        piv[j]=i;j+=1
    return M,piv[:j]
def null(M,p):
    R,piv=rref(M,p);free=np.setdiff1d(np.arange(M.shape[1]),piv);Z=np.zeros((M.shape[1],len(free)),np.int64);Z[free,np.arange(len(free))]=1;Z[piv,:]=-R[:len(piv),free]%p;assert not np.any(M@Z%p);return Z

def right(M,p):
    _,piv=rref(M,p);assert len(piv)==M.shape[0];R,p2=rref(np.column_stack((M[:,piv],np.eye(M.shape[0],dtype=np.int64))),p);R0=np.zeros((M.shape[1],M.shape[0]),np.int64);R0[piv]=R[:,M.shape[0]:];assert np.array_equal(M@R0%p,np.eye(M.shape[0],dtype=np.int64));return R0
for a,m in [(9,9),(11,12)]:
    r=ceildiv(a*m*m,a+2*m-2);t=r//2;h=m//2;d=a+m-1;sig=r*(a+2*m-2)-a*m*m
    rng=np.random.default_rng(2026120905+a*100+m);X=rng.integers(1,997,(r,a));W=rng.integers(1,997,(r,m));U=np.zeros_like(W);U[:t,:h]=W[:t,:h];S,C,K=mats(X,W,U)
    sj,sk=np.triu_indices(m);aj,ak=np.triu_indices(m,1);E=np.tile((sj<h)&(sk>=h),a);F=np.tile((aj<h)&(ak>=h),a)
    D1,D2=S[~E,:t*d],S[~E,t*d:];E1,E2=S[E,:t*d],S[E,t*d:];K1,K2=K[~F,:],K[F,:];delta=K.shape[0]-K.shape[1]
    for p in [1009,1013]:
        R1,R2=right(E1,p),right(E2,p);N1,N2=null(E1,p),null(E2,p);B1=D1@N1%p;B2=D2@N2%p;B=np.column_stack((B1,B2));rb=rank(B,p);beta=rank(B1,p)+rank(B2,p)-rb;Z=K2@null(K1,p)%p;rz=rank(Z,p);Theta=(D1@R1-D2@R2)%p
        theta=rank(np.column_stack((B,Theta)),p)-rb;thetaZ=rank(np.column_stack((B,Theta@Z%p)),p)-rb
        assert rz==E1.shape[0]-delta and theta==D1.shape[0]-rb==E1.shape[0]-delta-sig+beta
        assert thetaZ==theta
        print(a,m,p,'E',E1.shape[0],'Z',rz,'B1',rank(B1,p),'B2',rank(B2,p),'beta',beta,'sigma',sig,'theta',theta,'thetaZ',thetaZ,flush=True)
