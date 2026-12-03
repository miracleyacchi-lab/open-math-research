"""Independent replay: no imports from verify.py or base.py.
Use stored literal factors, independent elimination/back substitution, actual (unscaled)
left relation rows of the projected derivative. Also check complete original Jacobians.
"""
import numpy as np
from pathlib import Path

def eliminate(A,p):
    A=np.asarray(A,np.int64).copy()%p; i=0;piv=[]
    for j in range(A.shape[1]):
        if i==len(A):break
        where=np.flatnonzero(A[i:,j]);
        if not len(where):continue
        k=i+int(where[0]);A[[i,k]]=A[[k,i]];A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        A[i+1:,j:]=(A[i+1:,j:]-A[i+1:,j,None]*A[i,None,j:])%p
        piv.append(j);i+=1
    return A,piv

def rank(A,p):return len(eliminate(A,p)[1])
def kernel(A,p):
    R,piv=eliminate(A,p);free=[i for i in range(A.shape[1]) if i not in piv]
    N=np.zeros((A.shape[1],len(free)),np.int64);N[free,np.arange(len(free))]=1
    for i,j in reversed(list(enumerate(piv))):N[j]=-(R[i,j+1:]@N[j+1:])%p
    assert not np.any(A@N%p)
    return N

def rows(X,Y):return (X[:,:,None]*Y[:,None,:]).reshape(len(X),-1)

def projected(path):
    d=np.load(path);X,Y,Z0,Z1,p=[d[k] for k in ('X','Y','Z0','Z1','p')];p=int(p);r,a=X.shape;b=Y.shape[1];c=Z0.shape[1]
    assert rank(rows(X,Y),p)==r
    G=[np.flatnonzero(Z0[:,h]) for h in range(c)];basis=[]
    for T in G:
        P=kernel(X[T],p);Q=kernel(Y[T],p);assert P.shape==(a,a-len(T)) and Q.shape==(b,b-len(T))
        x=X@P%p;y=Y@Q%p;N=kernel(rows(x,y),p)
        assert N.shape[1]==(a-len(T))*(b-len(T))-(r-len(T))
        basis.append((x,y,N))
    offsets=np.cumsum([0]+[H.shape[1] for _,_,H in basis]);S=[]
    for T in G:
        for u,i in enumerate(T):
            for j in T[u+1:]:
                coeff=(Z1[i]-Z1[j])%p
                for k,l in ((i,j),(j,i)):
                    row=np.zeros(offsets[-1],np.int64)
                    for h in np.flatnonzero(coeff):
                        x,y,H=basis[h];row[offsets[h]:offsets[h+1]]=coeff[h]*(np.outer(x[k],y[l]).ravel()@H)%p
                    S.append(row)
    got=rank(np.asarray(S),p);assert got==offsets[-1]
    print('REPLAY_PROJECTED',path.name,p,got,'of',offsets[-1],flush=True)

def original(path):
    d=np.load(path);X,Y,Z,p=[d[k] for k in ('X','Y','Z','p')];p=int(p);a,b,c=[v.shape[1] for v in (X,Y,Z)];M=[]
    for x,y,z in zip(X,Y,Z):
        yz=np.outer(y,z).ravel();M.append(np.kron(np.eye(a,dtype=np.int64),yz))
        M.append((x[None,:,None,None]*np.eye(b,dtype=np.int64)[:,None,:,None]*z[None,None,None,:]).reshape(b,-1))
        xy=np.outer(x,y);M.append((xy[None,:,:,None]*np.eye(c,dtype=np.int64)[:,None,None,:]).reshape(c,-1))
    got=rank(np.vstack(M),p);assert got==a*b*c
    print('REPLAY_ORIGINAL',path.name,p,got,'of',a*b*c,flush=True)
if __name__=='__main__':
    here=Path(__file__).parent
    for f in sorted(here.glob('witness_*.npz')):projected(f)
    for f in sorted(here.glob('cycle_*.npz')):
        if 'literal' not in f.name:projected(f)
