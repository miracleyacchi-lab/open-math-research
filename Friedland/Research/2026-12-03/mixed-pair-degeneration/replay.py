"""Independent replay of saved actual coefficients, using NumPy elimination.
Does not use verify.py, its planned receiver assignments, or its cross relations.
Rebuilds all literal contraction constraints and computes their actual left nullspaces.
"""
from pathlib import Path
import numpy as np

def rref(A,p,full=True):
    A=np.array(A,np.int64,copy=True)%p;P=[];h=0
    for j in range(A.shape[1]):
        if h==A.shape[0]: break
        w=np.flatnonzero(A[h:,j])
        if not len(w):continue
        i=h+w[0];A[[h,i]]=A[[i,h]];A[h]*=pow(int(A[h,j]),-1,p);A[h]%=p
        v=A[:,j].copy();v[h]=0
        if not full:v[:h]=0
        ids=np.flatnonzero(v)
        A[ids]=(A[ids]-v[ids,None]*A[h])%p
        P.append(j);h+=1
    return A,P

def rank(A,p):return len(rref(A,p,False)[1])
def null(A,p):
    R,P=rref(A,p);Q=sorted(set(range(A.shape[1]))-set(P));N=np.zeros((A.shape[1],len(Q)),np.int64)
    if Q:N[Q,np.arange(len(Q))]=1;N[P,:]=-R[:len(P),Q]%p
    assert not np.any(A@N%p)
    return N

def projected(f):
    z=np.load(f);X,Y,Z0,Z1,p=z['X'],z['Y'],z['Z0'],z['Z1'],int(z['p']);r,a=X.shape;b=Y.shape[1];c=Z0.shape[1]
    s=a+b-2;D=a*b-r
    V=null(np.einsum('ri,rj->rij',X,Y).reshape(r,a*b),p);assert V.shape[1]==D
    U=[]
    for x,y in zip(X,Y):
        Q=np.vstack((np.kron(np.eye(a,dtype=np.int64),y[None,:]),np.kron(x[None,:],np.eye(b,dtype=np.int64))))@V%p
        _,J=rref(Q.T,p,False);assert len(J)==s;U.append(Q[J])
    assert np.all(Z0.sum(axis=1)==1) and np.all((Z0==0)|(Z0==1))
    G=[np.flatnonzero(Z0[:,g]) for g in range(c)];W=[];L=[]
    for I in G:
        A=np.vstack([U[i] for i in I]);W.append(null(A,p));L.append(null(A.T,p).T)
        assert W[-1].shape[1]==(a-len(I))*(b-len(I))-(r-len(I))
    delta=sum(w.shape[1] for w in W);left=sum(l.shape[0] for l in L)
    assert left-delta==r*(a+b+c-2)-a*b*c==0
    R=np.block([[L[g]@np.vstack([(Z1[i,h]*U[i])%p for i in I])@W[h]%p for h in range(c)] for g,I in enumerate(G)])
    assert R.shape==(delta,delta) and rank(R,p)==delta
    print('PROJECTED_REPLAY',f.name,'initial_corank',delta,'actual_projected_rank',delta,flush=True)

def literal(f):
    z=np.load(f);X,Y,Z,p=z['X'],z['Y'],z['Z'],int(z['p']);r,a=X.shape;b=Y.shape[1];c=Z.shape[1];rows=[]
    for x,y,z in zip(X,Y,Z):
        rows.extend(np.kron(e,np.kron(y,z)) for e in np.eye(a,dtype=np.int64))
        rows.extend(np.kron(x,np.kron(e,z)) for e in np.eye(b,dtype=np.int64))
        rows.extend(np.kron(x,np.kron(y,e)) for e in np.eye(c,dtype=np.int64))
    assert rank(np.asarray(rows),p)==a*b*c
    print('LITERAL_REPLAY',f.name,'rank',a*b*c,flush=True)

if __name__=='__main__':
    P=sorted(Path('.').glob('projected_*.npz'));L=sorted(Path('.').glob('witness_*.npz'))
    for f in P:projected(f)
    for f in L:literal(f)
    print('SUMMARY',len(P),len(L),flush=True)
