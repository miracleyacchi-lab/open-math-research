"""Required fixed matrices for s=2, seed 0. Compact replay of required.py/check.py."""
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

def mat(n,w,K,p,marked=True,add=True):
    rng=np.random.default_rng(2026121111+1000003*n+10007*w+101*K)
    t=np.arange(1,n+1,dtype=np.int64);u=np.arange(n+1,n+w+1,dtype=np.int64)
    a=rng.integers(1,1000,n);v=rng.integers(1,1000,w)
    G=rng.integers(1,1000,(n,2));L=rng.integers(1,1000,(n+w,K))
    M=[]
    if marked:
        for j in range(n):
            row=np.zeros((n,K),dtype=np.int64);row[j]=L[j];M.append(row.ravel())
            C=np.array([(int(a[i])-int(a[j]))*pow(int(t[j]-t[i]),-1,p)%p if i!=j else 0 for i in range(n)])
            for z in range(2):M.append(((G[:,z]*C)[:,None]*L[j][None,:]).ravel()%p)
    for j in range(w):
        C=np.array([(int(a[i])-int(v[j]))*pow(int(u[j]-t[i]),-1,p)%p for i in range(n)])
        for z in range(2):M.append(((G[:,z]*C)[:,None]*L[n+j][None,:]).ravel()%p)
    if add:
        for z in range(2):
            for a in range(K):
                row=np.zeros((n,K),dtype=np.int64);row[:,a]=G[:,z];M.append(row.ravel())
    return np.array(M)

def profiles():
    out={(6,0,3,False)}
    for K in range(4,7):
        for w in range(3*(K-3)+1):out.add((6,w,K,False))
    for n in range(12,18):
        out.add((n,0,3,True))
        for K in range(4,7):
            for w in range((n*(K-3)-2*K+1)//2+1):out.add((n,w,K,True))
    for e in range(6,10):
        n=e+2
        for w in range(e):
            D=e*(e-1+w)-2*(3+w)
            for M in (D//e,(D+e-1)//e):out.add((n,w,n+w-M,True))
    return sorted(out)

if __name__=='__main__':
    count=0
    for n,w,K,add in profiles():
        for p in (1009,1013):
            assert rank(mat(n,w,K,p,True,add),p)==min(n*K,3*n+2*w+(2*K if add else 0)),(n,w,K,add,p)
            count+=1
    for n,w,add in ((2,2,False),(4,2,True),(5,3,True)):
        for p in (1009,1013):
            assert rank(mat(n,w,2,p,False,add),p)==2*n
            count+=1
    print('REQUIRED_TYPES',len(profiles())+3,'PRIME_CHECKS',count)
