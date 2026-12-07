import numpy as np
from itertools import product

# Modular elimination; all intermediate products < 1013^2.
def rank(a,p):
    a=np.array(a,dtype=np.int64)%p
    if a.ndim!=2: raise ValueError(a.shape)
    r=0
    for j in range(a.shape[1]):
        ids=np.flatnonzero(a[r:,j])
        if not len(ids): continue
        k=r+ids[0]; a[[r,k]]=a[[k,r]]
        a[r,j:]=a[r,j:]*pow(int(a[r,j]),-1,p)%p
        a[r+1:,j:]=(a[r+1:,j:]-a[r+1:,j,None]*a[r,j:])%p
        r+=1
        if r==len(a): break
    return r

def calc(h,k,z,P,c0,c1,p,rng):
    # k marks + P common rank-one evaluation rows (two copies each).
    N=h*h; K=k+P
    y=rng.integers(0,p,size=(K+c0+c1,h)); v=rng.integers(0,p,size=y.shape)
    slope=rng.choice(np.arange(1,p),size=z,replace=False)
    outer=lambda a,b:np.outer(a,b).ravel()
    base=[]; core=[]; unit=np.eye(h,dtype=np.int64); zero=np.zeros(N,dtype=np.int64)
    for l in range(K):
        w=outer(y[l],v[l]); base.extend([np.r_[w,zero],np.r_[zero,w]])
    for l in range(z):
        for e in unit:
            for w in [outer(e,v[l]),outer(y[l],e)]: core.append(np.r_[w,slope[l]*w])
    U=max(0,N-K); J=min(U,z*(2*h-z-1)) if z<=h else U
    M=0 if z==0 else min(U,2*h-2) if z==1 else min(2*U,2*z*(h-1))
    assert rank(np.array(base+core).reshape(-1,2*N),p)==2*(N-U)+M
    for j,c in enumerate([c0,c1]):
        for l in range(K+(0 if j==0 else c0),K+(c0 if j==0 else c0+c1)):
            w=outer(y[l],v[l]); base.append(np.r_[w,zero] if j==0 else np.r_[zero,w])
    R0=max(0,U-c0); R1=max(0,U-c1)
    expected=max(0,R0+R1-M,R0-J,R1-J)
    actual=2*N-rank(np.array(base+core).reshape(-1,2*N),p)
    assert actual==expected,(h,k,z,P,c0,c1,actual,expected)
    return expected

if __name__=='__main__':
    for p in [1009,1013]:
        rng=np.random.default_rng(10000+p); count=0; retries=0
        for h in range(2,9):
            for k in sorted(set([1,2,h,h+1,min(h*h,2*h),h*h])):
                for z in sorted(set([0,1,min(2,k),min(3,k),min(h,k),k])):
                    for P in sorted(set([0,max(0,(h*h-k)//2)])):
                        U=h*h-k-P
                        for c0,c1 in [(0,0),(U//3,U//2),(0,U),(U//2,U//2)]:
                            for attempt in range(4):
                                try: calc(h,k,z,P,c0,c1,p,rng); break
                                except AssertionError:
                                    retries+=1
                                    if attempt==3: raise
                            count+=1
        print(f'GF({p}): {count} cases passed; {retries} initial rank failures/retries')
