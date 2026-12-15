import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np
import sys,json
p=1009
inv=[0]+[pow(i,-1,p) for i in range(1,p)]
def reduce(A,ker=True):
    # Panel Gaussian elimination over F_1009; only integers exactly represented by float64.
    m,n=A.shape
    assert max(m,n)<=20000 and A.dtype==np.float64
    M=np.hstack((A,np.eye(m))) if ker else A.copy()
    piv=[]; r=0
    for j in range(0,n,48):
        if r==m:break
        w=min(n-j,48)
        small=M[r:,j:j+w].copy()
        perm=np.arange(m-r)
        steps=[]
        h=0
        for l in range(w):
            col=small[h:,l]%p
            ids=np.flatnonzero(col)
            if not ids.size:continue
            i=h+ids[0]
            small[[i,h]]=small[[h,i]]
            perm[[i,h]]=perm[[h,i]]
            steps.append((l,inv[int(small[h,l]%p)]))
            small[h]=(small[h]%p*steps[-1][1])%p
            small[h+1:]-=(small[h+1:,l:l+1]%p)*small[h]
            piv.append(j+l)
            h+=1
            if h==m-r: break
        if not h:continue
        # Reconstruct reduced pivot rows by their h x h coordinate inverse.
        Q=M[r+perm[:h],j:].copy()
        labels=[l for l,v in steps]
        T=Q[:,labels].copy()
        I=np.eye(h)
        for s,(l,v) in enumerate(steps):
            assert T[s,s]%p*v%p==1
            I[s]=(I[s]%p*v)%p
            T[s]=(T[s]%p*v)%p
            z=(T[:,s:s+1]%p); z[s]=0
            I-=z*I[s]
            T-=z*T[s]
        Q=(I%p@Q)%p
        changed=np.nonzero(perm!=np.arange(m-r))[0]
        M[r+changed,j:]=M[r+perm[changed],j:]
        M[:,j:] -= M[:,[j+l for l in labels]] @ Q
        # Keep all prior inactive coordinates zero on current pivot rows, free entries are already determined.
        M[:,j:] -= np.floor(M[:,j:]/p)*p
        M[r:r+h,j:]=Q
        r+=h
    if not ker:return len(piv)
    free=np.setdiff1d(np.arange(n),np.array(piv,dtype=int))
    B=np.zeros((n,len(free)))
    B[free]=np.eye(len(free)); B[piv]=(-M[:r,free])%p
    K=M[r:,n:].copy()
    assert not np.any((A@B)%p) and not np.any((K@A)%p)
    return K,B

def arith(b,c):
    r=(4*b*c+b+c+1)//(b+c+2)
    if r%2==0:return None
    m=r//2;n=m+1;D=m-b;d=D+2;k=b-D-1;L=c-n
    delta=k*L-m*d
    if delta<=0:return None
    assert 0<delta<=D and k>=d+1 and L>d and L<m
    assert n*(d+1)>=(k+1)*(L+1)+delta
    q,v=divmod(m,L)
    assert v>0
    if q==1:assert v>=2*delta
    else:assert (q-1)*(L//2)>=delta
    a0=(n+L)//(L+1)
    assert k+1-a0>=d
    widths=[((i+1)*m+L-1)//L-i*m//L for i in range(d)]
    assert all(q+1<=x<=q+2 for x in widths) and sum(widths)<=b
    assert k*L-d*m==delta and delta<L
    return m,n,D,d,k,L,delta

def test(b,c,seed=1):
    m,n,D,d,k,L,s=arith(b,c)
    M=m-s
    rng=np.random.Generator(np.random.PCG64(seed))
    def rnd(*shape):return rng.integers(0,p,shape).astype(np.float64)
    tG=np.r_[np.arange(1,M+1),np.arange(1,s+1)].astype(int)
    tH=np.arange(1,n+1).astype(int)
    YG=np.zeros((m,b))
    YG[:M,:b-s]=rnd(M,b-s);YG[M:,b-s:]=np.eye(s)
    YH=rnd(n,b)
    XG=rnd(m,2); XH=rnd(n,2)
    ZG=rnd(m,L);ZH=rnd(n,L+1+s)
    # Third-factor coordinates: ZG modulo H, ZH modulo G plus values along each twin.
    # The two projections have full rank; the arbitrary kernel gluing is immaterial.
    # In particular realizable choices of gluing form an open set; rank is a polynomial test.
    def kernel(Y,t):
        return reduce(np.hstack((Y,Y*t[:,None]))%p)[1]
    PG=kernel(YG,tG);PH=kernel(YH,tH)
    assert PG.shape==(2*b,k+1) and PH.shape==(2*b,k)
    alpha=np.zeros((2*b,s))
    for i in range(s):alpha[b-s+i,i]=-tG[i];alpha[2*b-s+i,i]=1
    def rows(i,Y,t,X,count,other=None):
        B=np.zeros((2,2*b))
        B[0,:b]=B[1,b:]=Y[i]
        ids=np.array([j for j in range(count) if j!=other],dtype=int)
        # Regular kernel for the ordinary rows, restricted to w_twin=0 at a partner.
        K=reduce(Y[ids])[0]
        A=np.array([((X[j]-X[i])*inv[int(t[j]-t[i])%p])%p for j in ids])
        raw=(A[:,:,None]*Y[ids,None,:]).reshape(len(ids),2*b)%p
        B=np.vstack((B,K@raw%p))
        if other is not None:
            extra=((X[other]-X[i])[:,None]*Y[other,None,:]).reshape(1,2*b)%p
            B=np.vstack((B,extra))
        return B
    U=[]
    for i in range(m):
        partner=i+M if i<s else i-M if i>=M else None
        B=rows(i,YG,tG,XG,M,partner)
        assert len(B)==d+int(i<s)
        U.append(np.kron((B@PH)%p,ZG[i:i+1])%p)
    U=np.vstack(U)
    V=[]
    for j in range(n):
        B=rows(j,YH,tH,XH,n)
        assert len(B)==d+1
        A=np.kron((B@PG)%p,ZH[j:j+1,:L+1])%p
        E=((B@alpha)%p*ZH[j:j+1,L+1:])%p
        V.append(np.hstack((A,E)))
    V=np.vstack(V)
    assert U.shape==(k*L,k*L) and V.shape==(n*(d+1),(k+1)*(L+1)+s)
    a=reduce(U,False);z=reduce(V,False)
    return [b,c,s,seed,U.shape[1],a,V.shape[1],z]

if __name__=="__main__":
    cases=[(b,c) for b in range(4,301) for c in range(b+3,3*(b-1)) if arith(b,c)]
    print("imbalanced route count through b=300:",len(cases))
    print("b c delta seed Hcolumns Hrank Gcolumns Grank")
    for b,c in cases:
        if b>43 and (b,c) not in ((63,75),(68,90),(85,117)):continue
        ans=test(b,c)
        print(*ans,flush=True)
        assert ans[4]==ans[5] and ans[6]==ans[7]
