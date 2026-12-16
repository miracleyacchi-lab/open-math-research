# Independent unreduced equations, one target column at a time.
import numpy as np
P=1009
rng=np.random.default_rng(190317)
def rref(A,n):
    A=np.array(A,dtype=np.int64).reshape(-1,n)%P
    piv=[]; r=0
    for j in range(n):
        z=np.flatnonzero(A[r:,j])
        if len(z)==0: continue
        t=r+int(z[0]); A[[r,t]]=A[[t,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,P)%P
        idx=np.flatnonzero(A[:,j]); idx=idx[idx!=r]
        A[idx,j:]=(A[idx,j:]-A[idx,j,None]*A[r,j:])%P
        piv.append(j); r+=1
        if r==len(A):break
    return A,piv

def kernel(A,p):
    R,piv=rref(A,p); free=[i for i in range(p) if i not in piv]
    F=np.zeros((len(free),p),dtype=np.int64)
    for t,j in enumerate(free):
        F[t,j]=1;F[t,piv]=-R[:len(piv),j]%P
    return F

def rank_for_col(X,Y,F,k,s,mark=None,selfcol=None):
    N,p=X.shape; n=Y.shape[1]; q=len(F)
    if q==0 or N==0:return (0,0)
    rows=[]; I=np.eye(q,dtype=np.int64)
    def add(weights,coeffs):
        for f in coeffs:
            rows.append(np.outer(weights,f).reshape(-1)%P)
    for h in range(N):
        e=np.zeros(N,dtype=np.int64); e[h]=1
        add(e,[F@X[h]])
        if selfcol is not None and Y[h,selfcol]!=0:add(e,I)
    for i in range(p):
        for u in range(n):
            weights=X[:,i]*Y[:,u]%P
            if i>=k and u>=s:add(weights,I)
            elif i<k and u>=s:
                add(weights,[F[:,i]])
                if mark==i:add(weights,I)
            elif i>=k and u<s:
                add(weights,[F[:,u]])
                if mark==u:add(weights,I)
    return len(rref(rows,N*q)[1]),N*q

def rand(shape): return rng.integers(0,P,size=shape,dtype=np.int64)
def cap(p,k,n,H,s,j,q):
    if q<=1:return True
    N=p*n-H-s; B=p-k+j; C=n-s; d=q-1; A=p-1-j; Z,l=divmod(A,d)
    S=C*B+C*A//d+(s*(p-k)//d if d<=s else 0)
    M=max(0,N-C*(B+Z));h=min(s,d);v=max(0,M-(p-k))
    return N<=S or (h*v+(d-h)*M<=C*l and (not h or v<=C) and (d==h or M<=C))

def distinct(p,k,n,H,s,m,G,t):
    N=p*n-H-s
    qs=[max(q for q in range(p-int(w<t)+1) if cap(p,k,n,H,s,int(w<t),q)) for w in range(m)]
    for w in range(m):
        u=min(qs[w],sum(qs)-G);qs[w]-=u
    assert sum(qs)==G
    X,Y=rand((N,p)),rand((N,n))
    ranks=[]
    for w,q in enumerate(qs):
        mark=s+w if w<t else None
        F=rand((q,p))
        if mark is not None:F[:,mark]=0
        assert len(rref(F,p)[1])==q
        rr=rank_for_col(X,Y,F,k,s,mark)
        assert rr[0]==rr[1],(p,k,n,H,s,m,G,t,qs,rr)
        ranks.append(rr[0])
    print('distinct', (p,k,n,H,s,m,G,t),'q',qs,'rank',sum(ranks))

def selftest(p,k,n,H,s,qs):
    assert sum(qs)==H and len(qs)==n
    X=[];Y=[];Fs=[]
    for w,q in enumerate(qs):
        mark=w if w<s else None
        N=p-q-int(mark is not None)
        x=rand((N,p)); rows=list(x)
        if mark is not None:rows.append(np.eye(p,dtype=np.int64)[mark])
        F=kernel(rows,p);assert len(F)==q
        Fs.append(F);X.extend(x);Y.extend([np.eye(n,dtype=np.int64)[w]]*N)
    X=np.array(X,dtype=np.int64).reshape(-1,p);Y=np.array(Y,dtype=np.int64).reshape(-1,n)
    ranks=[]
    for w,F in enumerate(Fs):
        rr=rank_for_col(X,Y,F,k,s,w if w<s else None,w)
        assert rr[0]==rr[1],(p,k,n,H,s,qs,rr)
        ranks.append(rr[0])
    print('self', (p,k,n,H,s),'q',qs,'rank',sum(ranks))

if __name__=='__main__':
    distinct(13,6,1,3,0,3,15,1)
    distinct(15,6,4,21,1,4,21,1)
    selftest(13,6,1,3,0,[3]);selftest(13,6,1,4,0,[4])
    selftest(13,5,3,18,1,[12,3,3]);selftest(13,5,1,2,0,[2]);selftest(13,5,1,3,0,[3]);selftest(14,6,1,3,0,[3]);selftest(14,6,1,4,0,[4]);selftest(14,6,2,5,0,[2,3]);selftest(15,6,2,5,0,[2,3]);selftest(15,6,1,3,0,[3]);selftest(15,6,1,4,0,[4]);selftest(15,6,1,2,0,[2])
    print('PASS: 14 actual catalog systems (unreduced, split target; no chart elimination).')

# Observed ranks: 150,798,30,36,360,22,30,33,40,115,125,36,44,26.
