"""Independent tangent-first conormal checks, exact arithmetic mod 1009."""
import numpy as np
P=1009
rng=np.random.default_rng(2026121704)
def null(A,n):
    A=np.asarray(A,dtype=np.int64).reshape(-1,n).copy()%P
    piv=[]; h=0
    for j in range(n):
        ids=np.flatnonzero(A[h:,j])
        if not len(ids):continue
        i=h+int(ids[0]); A[[i,h]]=A[[h,i]]
        A[h,j:]=A[h,j:]*pow(int(A[h,j]),-1,P)%P
        ids=np.flatnonzero(A[:,j]);ids=ids[ids!=h]
        A[ids,j:]=(A[ids,j:]-A[ids,j,None]*A[h,j:])%P
        piv.append(j);h+=1
        if h==len(A):break
    free=[j for j in range(n) if j not in piv]
    K=np.zeros((len(free),n),dtype=np.int64)
    for i,j in enumerate(free):
        K[i,j]=1; K[i,piv]=-A[:h,j]%P
    return K

def products(p,n,H,s,offset):
    N=p*n-H-s
    X=rng.integers(0,P,(N,p),dtype=np.int64);Y=rng.integers(0,P,(N,n),dtype=np.int64)
    R=np.array([np.kron(x,y) for x,y in zip(X,Y)],dtype=np.int64)
    marks=np.zeros((s,p*n),dtype=np.int64)
    for i in range(s):marks[i,(offset+i)*n+i]=1
    return X,Y,np.vstack((R,marks))

def check(v):
    p,k,n,H,s,m,G,t,same=v
    X,Y,R=products(p,n,H,s,0)
    if same: U,V,D=X,Y,R
    else: U,V,D=products(p,m,G,t,s)
    assert len(null(R,p*n))==H
    F=null(D,p*m); assert len(F)==G
    z=max(0,G-(p+n-2 if same else m)); bases=[]
    eyeP=np.eye(p,dtype=np.int64);eyeM=np.eye(m,dtype=np.int64)
    for x,y in zip(X,Y):
        tangent=[np.kron(x,e) for e in eyeM]
        if same:tangent += [np.kron(e,y) for e in eyeP]
        K=null(np.asarray(tangent)@F.T,G)
        assert len(K)==z,(v,len(K),z)
        bases.append(K)
    N=len(X); A=N*z
    if A==0:return N,z,0,0
    K=np.stack(bases);W=(K@F)%P
    rows=[]
    def add(weights,coeff):
        for j in range(coeff.shape[2]):rows.append((weights[:,None]*coeff[:,:,j]).reshape(-1)%P)
    for i in range(k,p):
        for u in range(s,n):add(X[:,i]*Y[:,u]%P,K)
    off=0 if same else s
    def private(i,u,vv):
        weights=X[:,i]*Y[:,u]%P
        add(weights,W[:,:,vv*m:(vv+1)*m])
        if off<=vv<off+t:add(weights,W[:,:,vv-off::m])
    for i in range(k):
        for u in range(s,n):private(i,u,i)
    for u in range(s):
        for i in range(k,p):private(i,u,u)
    rank=A-len(null(rows,A));assert rank==A,(v,rank,A)
    return N,z,A,rank

auto=[(13,6,3,14),(14,6,3,15),(21,5,3,22),(21,6,4,23),(22,5,3,23),(22,6,4,24),(23,5,3,24),(23,6,4,25),(24,5,3,25),(24,6,4,26),(4,4,3,5),(17,6,3,18),(18,6,3,19),(19,6,3,20),(20,6,3,21),(20,6,4,22),(22,6,3,23),(23,6,3,24)]
rows=[(p,k,n,H,1,n,H,1,1) for p,k,n,H in auto]
rows += [(13,6,3,15,1,3,15,1,1),(13,6,3,16,1,3,16,1,1),(14,6,3,15,1,3,15,1,0),(13,6,3,14,1,1,4,0,0),(13,5,1,2,0,3,18,1,0)]
for v in rows:
    for attempt in range(1,5):
        try:
            N,z,A,rank=check(v); print(v,'N',N,'z',z,'columns',A,'rank',rank,'attempt',attempt);break
        except AssertionError as e:
            if attempt==4:raise
print('PASS',len(rows),'systems; 18 automatic, 5 positive-dimensional compressed checks')
