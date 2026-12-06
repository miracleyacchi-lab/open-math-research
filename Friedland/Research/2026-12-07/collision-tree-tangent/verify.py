import numpy as np
from math import ceil

# All arrays are reduced after each elimination step. Products < p^2 fit int64.
def rank(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p
    n,m=A.shape;i=0
    for j in range(m):
        v=np.flatnonzero(A[i:,j])
        if not len(v):continue
        k=i+int(v[0]);A[[i,k]]=A[[k,i]]
        A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        if i+1<n:
            A[i+1:,j:]=(A[i+1:,j:]-A[i+1:,j,None]*A[i,None,j:])%p
        i+=1
        if i==n:break
    return i

def groups(ms):
    starts=np.cumsum([0]+list(ms))
    return [list(range(starts[j],starts[j+1])) for j in range(len(ms))]

def setup(ms,mode):
    b=len(ms); gs=groups(ms);r=sum(ms)
    owner=np.repeat(np.arange(b),ms)
    # E[j,i] is the set of x labels evaluated against z_i in target column j.
    E=[[set() for _ in range(r)] for j in range(b)]
    for j,g in enumerate(gs):
        for i in g:
            for k in g:
                if i==k:continue
                if mode=='one':dst=(j+1)%b
                else:
                    split=len(g)//2
                    dst=(j+1+int((g.index(i)<split)==(g.index(k)<split)))%b
                E[dst][i].add(k)
    return gs,owner,E

def cert(a,b,c,ms,mode):
    gs,owner,E=setup(ms,mode);r=sum(ms); result=[]
    for j in range(b):
        q=a-ms[j];s=c-ms[j]
        active=[i for i in range(r) if E[j][i]]
        assert all(owner[i]!=j for i in active)
        assert len(active)<=s,(j,len(active),s)
        cap=r-ms[j]-len(active)+sum(min(q,len(E[j][i])+1) for i in active)
        result.append((q*s,cap))
    return result

def column_matrix(X,Z,gs,E,j,p):
    a=X.shape[1];c=Z.shape[1];r=len(X)
    rows=[]
    for i in gs[j]:
        for l in range(c):rows.append(np.outer(X[i],np.eye(c,dtype=np.int64)[l]).reshape(-1))
        for l in range(a):rows.append(np.outer(np.eye(a,dtype=np.int64)[l],Z[i]).reshape(-1))
    for i in range(r):
        if i in gs[j]:continue
        rows.append(np.outer(X[i],Z[i]).reshape(-1))
        for l in E[j][i]:rows.append(np.outer(X[l],Z[i]).reshape(-1))
    return np.array(rows)%p

def actual_y(gs,p,eps,mode):
    b=len(gs);r=sum(map(len,gs));Y=np.zeros((r,b),dtype=np.int64)
    for j,g in enumerate(gs):
        for l,i in enumerate(g):
            Y[i,j]=1
            if mode=='one':Y[i,(j+1)%b]=eps*(l+1)%p
            else:
                Y[i,(j+1)%b]=eps*(1+int(l>=len(g)//2))%p
                Y[i,(j+2)%b]=eps*eps*(l+1)%p
    return Y

def tensor_J(X,Y,Z,p):
    r,a=X.shape;b=Y.shape[1];c=Z.shape[1]
    A=[]
    for i in range(r):
        x,y,z=X[i],Y[i],Z[i]
        A.extend(np.einsum('ij,k,l->ijkl',np.eye(a,dtype=np.int64),y,z).reshape(a,-1))
        A.extend(np.einsum('j,ik,l->ijkl',x,np.eye(b,dtype=np.int64),z).reshape(b,-1))
        A.extend(np.einsum('j,k,il->ijkl',x,y,np.eye(c,dtype=np.int64)).reshape(c,-1))
    return np.array(A)%p

def trial(a,b,c,m,mode,p,literal=True):
    ms=[m]*b;r=sum(ms);assert r==(a*b*c+a+b+c-3)//(a+b+c-2)
    gs,owner,E=setup(ms,mode)
    cc=cert(a,b,c,ms,mode);assert all(x<=y for x,y in cc)
    rng=np.random.default_rng(20261207+a*100+b+c+p)
    X=rng.integers(0,p,size=(r,a));Z=rng.integers(0,p,size=(r,c))
    ranks=[rank(column_matrix(X,Z,gs,E,j,p),p) for j in range(b)]
    assert all(x==a*c for x in ranks),(a,b,c,p,ranks)
    literal_rank=None
    if literal:
        Y=actual_y(gs,p,1,mode)
        literal_rank=rank(tensor_J(X,Y,Z,p),p)
        assert literal_rank==a*b*c,(a,b,c,p,literal_rank)
    print('PASS',a,b,c,'r',r,mode,'p',p,'columns',len(ranks),'column-rank',a*c,'full',literal_rank,flush=True)

if __name__=='__main__':
    examples=[(5,6,6,2,'one'),(6,7,11,3,'one'),(7,7,16,4,'two'),(7,8,17,4,'two'),(8,8,23,5,'two'),(10,10,27,6,'two')]
    # choose only expected-r cases by exact arithmetic; automatically find a few.
    examples=[]
    for a,b,m,mode in [(5,6,2,'one'),(6,7,3,'one'),(7,7,4,'two'),(7,8,4,'two'),(8,8,4,'one'),(10,10,6,'two'),(11,13,6,'two'),(13,17,8,'two')]:
        q=a-m;S=a+b-2;c=m*S//q
        if c<b or c>(a-1)*(b-1) or (a*b*c+S+c-1)//(S+c)!=b*m:continue
        examples.append((a,b,c,m,mode))
    for p in [1009,1013]:
        for a,b,c,m,mode in examples:trial(a,b,c,m,mode,p,literal=a*b*c<=1800)
