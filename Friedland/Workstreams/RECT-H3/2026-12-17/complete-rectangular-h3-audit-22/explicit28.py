"""Exact replay of 28 residual LOWER34 one-mark self tests. Requires numpy."""
import numpy as np
P=1009
rng=np.random.default_rng(220028)
CASES=[(4,4,3,6),(4,4,4,8),(5,5,3,8),(5,5,3,9),(5,5,3,7),(4,4,4,7),(5,5,4,10),(5,5,4,8),(5,5,3,11),(5,5,4,15),(4,4,4,10),(4,4,5,12),(5,5,4,9),(5,5,4,12),(5,5,4,14),(5,5,4,11),(5,5,5,12),(5,5,5,11),(5,5,5,19),(4,4,5,9),(4,4,5,10),(4,4,6,12),(5,5,5,10),(4,4,6,15),(4,4,6,14),(4,4,6,11),(6,6,4,19),(14,6,4,18)]
def null(A,n):
    A=np.asarray(A,dtype=np.int64).reshape(-1,n).copy()%P
    piv=[]; h=0
    for j in range(n):
        ids=np.flatnonzero(A[h:,j])
        if not len(ids): continue
        i=h+int(ids[0]); A[[i,h]]=A[[h,i]]
        A[h,j:]=A[h,j:]*pow(int(A[h,j]),-1,P)%P
        ids=np.flatnonzero(A[:,j]); ids=ids[ids!=h]
        A[ids,j:]=(A[ids,j:]-A[ids,j,None]*A[h,j:])%P
        piv.append(j); h+=1
        if h==len(A): break
    free=[j for j in range(n) if j not in piv]
    K=np.zeros((len(free),n),dtype=np.int64)
    for i,j in enumerate(free):
        K[i,j]=1; K[i,piv]=-A[:h,j]%P
    return K

def check(p,k,n,H):
    N=p*n-H-1
    X=rng.integers(0,P,(N,p),dtype=np.int64)
    Y=rng.integers(0,P,(N,n),dtype=np.int64)
    ep=np.eye(p,dtype=np.int64); en=np.eye(n,dtype=np.int64)
    F=null([np.kron(ep[0],en[0])]+[np.kron(x,y) for x,y in zip(X,Y)],p*n)
    assert len(F)==H
    z=max(0,H-p-n+2); Ks=[]
    for x,y in zip(X,Y):
        T=np.array([np.kron(x,e) for e in en]+[np.kron(e,y) for e in ep])
        K=null(T@F.T,H); assert len(K)==z
        Ks.append(K)
    K=np.stack(Ks); W=K@F%P; A=N*z
    rows=[]
    def add(i,u,C):
        w=X[:,i]*Y[:,u]%P
        for j in range(C.shape[2]):rows.append((w[:,None]*C[:,:,j]).reshape(-1)%P)
    for i in range(k,p):
        for u in range(1,n):add(i,u,K)
    for i in range(k):
        for u in range(1,n):
            add(i,u,W[:,:,i*n:(i+1)*n])
            if i==0:add(i,u,W[:,:,::n])
    for i in range(k,p):
        add(i,0,W[:,:,:n]);add(i,0,W[:,:,::n])
    rank=A-len(null(rows,A)); assert rank==A
    return A,rank

if __name__=='__main__':
    total=0
    for v in CASES:
        for trial in range(1,5):
            try:
                a,r=check(*v);break
            except AssertionError:
                if trial==4:raise
        print(*v,a,r,trial); total+=r
    print('PASS',len(CASES),'columns',total)
