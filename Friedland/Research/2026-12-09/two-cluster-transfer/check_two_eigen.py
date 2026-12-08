from check import *
for a,m in [(9,9),(9,10)]:
    r=ceildiv(a*m*m,a+2*m-2);t=r//2
    rng=np.random.default_rng(2026120905+a*100+m)
    X=rng.integers(1,997,(r,a));W=rng.integers(1,997,(r,m))
    for h in [1,m//2]:
        U=np.zeros_like(W);U[:t,:h]=W[:t,:h]
        S,C,K=mats(X,W,U)
        aj,ak=np.triu_indices(m,1);cross=np.tile((aj<h)&(ak>=h),a)
        Q=np.eye(K.shape[0],dtype=np.int64)[:,cross]
        cap=K.shape[0]-sum(max(0,(a*q-2*r)*(q-1)//2) for q in [h,m-h] if q>=1)
        J=np.block([[S,np.zeros((S.shape[0],K.shape[1]),np.int64)],[C,K]])
        for p in [1009,1013]:
            got=rank(np.column_stack((K,Q)),p);assert got==cap
            jj=rank(J,p)
            print(a,m,h,p,'cross+K',got,'cap',cap,'jet',jj,'/',a*m*m,flush=True)
