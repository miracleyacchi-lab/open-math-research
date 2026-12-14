# Independent concise replay, Python 3 + NumPy; exact arithmetic mod 1009.
from itertools import combinations
from math import comb
import numpy as np
P=1009
rng=np.random.default_rng(20261215)
def rnd(*s):return rng.integers(0,P,s,dtype=np.int64)
def rr(A):
    A=np.array(A,dtype=np.int64).copy()%P; m,n=A.shape; p=[]
    for j in range(n):
        r=len(p)
        if r==m:break
        ids=np.flatnonzero(A[r:,j])
        if not len(ids):continue
        i=r+int(ids[0]);A[[r,i]]=A[[i,r]];A[r]=A[r]*pow(int(A[r,j]),-1,P)%P
        c=A[:,j].copy();c[r]=0;A=(A-c[:,None]*A[r])%P;p.append(j)
    return A,p
def rk(A):return len(rr(A)[1])
def ker(A):
    A,p=rr(A);n=A.shape[1];f=[i for i in range(n) if i not in p]
    K=np.zeros((len(f),n),dtype=np.int64);K[np.arange(len(f)),f]=1
    K[:,p]=-A[:len(p),f].T%P;return K
def det(A):
    A=A.copy()%P;v=1
    for j in range(len(A)):
        ids=np.flatnonzero(A[j:,j])
        if not len(ids):return 0
        i=j+int(ids[0]);A[[j,i]]=A[[i,j]]
        if i!=j:v=-v
        p=int(A[j,j]);v=v*p%P;A[j]=A[j]*pow(p,-1,P)%P
        A[j+1:]=(A[j+1:]-A[j+1:,j:j+1]*A[j])%P
    return v%P
def ev(U,x):return (U.transpose(0,2,1)@x).T%P
def run(a,b,k,e,special):
    N=(a-k)*b-e;x0,x1=np.eye(a,dtype=np.int64)[:2]
    if special:
        X=[];Z=[];eye=np.eye(b,dtype=np.int64)
        for i in range(b):
            while True:
                C=rnd(a-k-1,a)
                if rk(np.vstack([C,x0,x1]))==a-k+1:break
            for c in C:X.append(c);Z.append(eye[i])
        W=np.array([[pow(i+1,j,P) for j in range(e)] for i in range(b)])
        for z in ker(W.T):X.append(x1);Z.append(z)
        X,Z=np.array(X),np.array(Z)
    else:X,Z=rnd(N,a),rnd(N,b)
    assert len(X)==N
    U=ker(np.einsum('ia,ib->iab',X,Z).reshape(N,a*b)).reshape(-1,a,b)
    assert len(U)==k*b+e and rk(ev(U,x0))==b
    rows=[];indices=list(combinations(range(b),e));D=comb(b,e)
    for _ in range(12*D):
        K0=ker(np.concatenate([ev(U,x) for x in rnd(k,a)]))
        if len(K0)!=e:continue
        K=(K0@U.reshape(len(U),-1)%P).reshape(e,a,b);E=ev(K,x0)
        if rk(E)!=e:continue
        w=np.array([det(E[list(I)]) for I in indices])
        if rk(np.array(rows+[w]))>len(rows):rows.append(w)
        if len(rows)==D:break
    assert len(rows)==D
    print((a,b,k,e), 'special' if special else 'generic', len(rows), '/', D)
if __name__=='__main__':
    for case in [(4,5,2,2),(5,7,3,3),(5,8,3,5),(6,8,4,4),(6,9,3,4)]:
        run(*case,True);run(*case,False)
