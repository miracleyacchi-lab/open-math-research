"""Replay the literal finite obligations in PROOF.md (NumPy integer arithmetic).
No random sampling; read SEEDS.json.  Run python replay.py.
"""
import json
from pathlib import Path
import numpy as np

def reduce(A,P):
    A=np.array(A,dtype=np.int64,copy=True)%P
    m,n=A.shape;r=0;piv=[]
    for j in range(n):
        I=np.flatnonzero(A[r:,j])
        if not len(I):continue
        i=r+int(I[0]);A[[r,i]]=A[[i,r]]
        A[r]=A[r]*pow(int(A[r,j]),-1,P)%P
        c=A[:,j].copy();c[r]=0;A=(A-c[:,None]*A[r])%P
        piv.append(j);r+=1
        if r==m:break
    return A,piv

def rank(A,P):return len(reduce(A,P)[1])

def null(A,P):
    R,piv=reduce(A,P);n=R.shape[1];free=[j for j in range(n) if j not in piv]
    N=np.zeros((n,len(free)),dtype=np.int64)
    for k,j in enumerate(free):
        N[j,k]=1
        for i,l in enumerate(piv):N[l,k]=-R[i,j]%P
    return N

def outer(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()
def jac(X,Y,Z,DX,DY,P):
    a=X.shape[1];b=Y.shape[1];t=Z.shape[1]
    I=np.eye(a,dtype=np.int64);J=np.eye(b,dtype=np.int64);K=np.eye(t,dtype=np.int64)
    C=[]
    for x,y,z in zip(X,Y,Z):
        C.extend(outer(e,y,z) for e in I)
        C.extend(outer(x,e,z) for e in J)
        C.extend(outer(x,y,e) for e in K)
    for x,y in zip(DX,DY):C.extend(outer(x,y,e) for e in K)
    return np.array(C,dtype=np.int64).T%P

def normal_lines(X,Z,P):
    a=X.shape[1];t=Z.shape[1]
    E=np.array([np.outer(x,z).ravel() for x,z in zip(X,Z)])
    I=np.eye(a,dtype=np.int64);J=np.eye(t,dtype=np.int64);N=[]
    assert rank(E,P)==len(X)
    for x,z in zip(X,Z):
        H=np.vstack([E,[np.outer(x,e).ravel() for e in J],[np.outer(e,z).ravel() for e in I]])
        K=null(H,P)
        assert K.shape==(a*t,1) and np.all(H@K%P==0)
        N.append(K[:,0])
    return np.array(N)

def main():
    data=json.loads(Path(__file__).with_name("SEEDS.json").read_text())
    for P in (1009,1013):
        for s in data["exception"]:
            u=s["u"];b=4+u
            X,Z,DX,DY=[np.array(s[k],dtype=np.int64) for k in ("X","Z","DX","DY")]
            Y=np.eye(b,dtype=np.int64)[:4];rr=[]
            for q in range(len(DX)+1):
                J=jac(X,Y,Z,DX[:q],DY[:q],P)
                expected=9*b-max(0,4+5*u-3*q,4+3*u-2*q)
                r=rank(J,P);assert r==rank(J.T,P)==expected
                rr.append(r)
            print(P,"exception u",u,rr)
        S=data["square4"];N=normal_lines(np.array(S["X"]),np.array(S["Z"]),P)
        assert rank(N,P)==rank(N.T,P)==7
        print(P,"4x4 normal span",7)
    print("ALL_LITERAL_SEEDS_PASSED")
if __name__=="__main__":main()
