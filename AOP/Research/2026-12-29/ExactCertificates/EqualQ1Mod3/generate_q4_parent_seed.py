#!/usr/bin/env python3
import sys,itertools,json,numpy as np
p=101
def matrix(P):
    X=np.array(list(itertools.product(range(4),repeat=3)),dtype=np.int64)
    Z=[]
    for a in P:
        a=np.asarray(a,dtype=np.int64); f=a[np.arange(3),X]
        b=[np.prod(f,axis=1)%p]
        for i in range(3):
            y=np.prod(np.delete(f,i,axis=1),axis=1)%p
            b += [y*(X[:,i]==k) for k in range(1,4)]
        Z.append(np.stack(b,axis=1))
    return np.concatenate(Z,axis=1).astype(np.int64)
def discover(Q):
    A=Q.copy();rr=list(range(len(Q)));pp=[]
    for j in range(50):
        i=next(i for i in range(j,len(A)) if A[i,j])
        A[[j,i]]=A[[i,j]];rr[j],rr[i]=rr[i],rr[j]
        u=int(A[j,j]);pp.append(u);A[j,j:]=A[j,j:]*pow(u,-1,p)%p
        A[j+1:,j:]=(A[j+1:,j:]-A[j+1:,j,None]*A[j,j:])%p
    d=1
    for u in pp:d=d*u%p
    return rr[:50],pp,d
def verify(C):
    P=C["points"];rr=C["rows"];pp=C["pivots"]
    assert len(P)==5 and all(len(Y)==3 and all(len(y)==4 and y[0]==1 and all(type(z)==int and 0<z<p for z in y) for y in Y) for Y in P)
    assert len(rr)==len(pp)==50 and len(set(rr))==50 and all(0<=i<64 for i in rr)
    Q=matrix(P)[rr];A=Q.copy();d=1
    for j,u in enumerate(pp):
        assert A[j,j]==u and 0<u<p
        d=d*u%p; A[j,j:]=A[j,j:]*pow(u,-1,p)%p
        A[j+1:,j:]=(A[j+1:,j:]-A[j+1:,j,None]*A[j,j:])%p
    # Fraction-free Bareiss on the integer representatives of fixed modular entries.
    B=Q.astype(object).tolist();prev=1
    for j in range(49):
        v=B[j][j]; assert v!=0
        for i in range(j+1,50):
            for k in range(j+1,50):
                n=v*B[i][k]-B[i][j]*B[j][k]
                assert n%prev==0
                B[i][k]=n//prev
            B[i][j]=0
        prev=v
    assert d==C["det"]==B[49][49]%p and d!=0
    print("PASS fixed 50x50 real tangent minor of (P^3)^3 at 5 points; det mod101 =",d)
    print("Exact Bareiss on integer representatives agrees; affine rank 50")
if __name__=="__main__":
    if len(sys.argv)==2:
        with open(sys.argv[1]) as f: verify(json.load(f))
    else:
        rng=np.random.default_rng(4771)
        P=[[[1]+rng.integers(1,p,3).tolist() for i in range(3)] for j in range(5)]
        rr,pp,d=discover(matrix(P));C={"points":P,"rows":rr,"pivots":pp,"det":d}
        print(json.dumps(C,separators=(",",":")));verify(C)
