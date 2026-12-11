"""Exact fixed endpoint rank replay for s=3,4, transcribed from executed check.py."""
import numpy as np
def rank(M,p):
    A=np.array(M,dtype=np.int64,copy=True)%p;k=0
    for j in range(A.shape[1]):
        if k==A.shape[0]:break
        ids=np.flatnonzero(A[k:,j])
        if not len(ids):continue
        i=int(ids[0])+k;A[[k,i]]=A[[i,k]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
        A[k+1:,j:]=(A[k+1:,j:]-A[k+1:,j,None]*A[k,j:])%p
        k+=1
    return k
def mat(s,n,w,K,p,seed=0,add=True,marked=True):
    rng=np.random.default_rng(2026121118+10000019*s+1000003*n+10007*w+101*K+seed)
    t=np.arange(1,n+1,dtype=np.int64);u=np.arange(n+1,n+w+1,dtype=np.int64)
    a=rng.integers(1,1000,n);v=rng.integers(1,1000,w)
    G=rng.integers(1,1000,(n,s));L=rng.integers(1,1000,(n+w,K))
    M=[]
    if marked:
        for j in range(n):
            row=np.zeros((n,K),dtype=np.int64);row[j]=L[j];M.append(row.ravel())
            C=np.array([(int(a[i])-int(a[j]))*pow(int(t[j]-t[i]),-1,p)%p if i!=j else 0 for i in range(n)])
            for z in range(s):M.append(((G[:,z]*C)[:,None]*L[j][None,:]).ravel()%p)
    for j in range(w):
        C=np.array([(int(a[i])-int(v[j]))*pow(int(u[j]-t[i]),-1,p)%p for i in range(n)])
        for z in range(s):M.append(((G[:,z]*C)[:,None]*L[n+j][None,:]).ravel()%p)
    if add:
        for z in range(s):
            for a in range(K):
                row=np.zeros((n,K),dtype=np.int64);row[:,a]=G[:,z];M.append(row.ravel())
    return np.array(M),G,L
def profiles(s):
    B=s*(s+1);N0=s*(s+2)
    out={(B,0,s+1,False,True)}
    for K in range(s+2,2*s+3):
        out.add((B,B*(K-s-1)//s,K,False,True))
    for n in range(N0,N0+B):
        out.add((n,0,s+1,True,True))
        for K in range(s+2,2*s+3):
            q=n*(K-s-1)-s*K
            for w in {q//s,(q+s-1)//s}:
                assert w>=0
                out.add((n,w,K,True,True))
    for n in range(2*s,3*s):out.add((n,n-s,s,True,False))
    return sorted(out)
def small(s,e):
    n=e+s;out=set()
    for w in range(e):
        D=e*(e-1+w)-s*(s+1+w)
        for M in {D//e,(D+e-1)//e}:
            out.add((n,w,n+w-M,True,True))
    return sorted(out)
def run(s,prof,label):
    bad=[];count=0
    for n,w,K,add,marked in prof:
        for p in (1009,1013):
            A,G,L=mat(s,n,w,K,p,0,add,marked)
            expected=min(n*K,((s+1)*n if marked else 0)+s*w+(s*K if add else 0))
            got=rank(A,p);count+=1
            if got!=expected:bad.append((n,w,K,add,marked,p,got,expected))
    print(s,label,len(prof),count,'bad',len(bad),bad,flush=True)
    return bad
if __name__=='__main__':
    for s in (3,4):
        assert not run(s,profiles(s),'required endpoints')
        for e in range(s+2,s*(s+1)):
            bad=run(s,small(s,e),f'e={e}')
            if e!=2*s+1:assert not bad
