import numpy as np
P=101
def rank(M,p=P):
    A=np.array(M,dtype=np.int64)%p
    k=0
    for j in range(A.shape[1]):
        piv=np.flatnonzero(A[k:,j])
        if not len(piv): continue
        i=k+int(piv[0]); A[[k,i]]=A[[i,k]]
        A[k]=(A[k]*pow(int(A[k,j]),-1,p))%p
        if k+1<A.shape[0]: A[k+1:]=(A[k+1:]-A[k+1:,j,None]*A[k])%p
        k+=1
        if k==A.shape[0]: break
    return k
def tangent_columns(X,Y,Z):
    a,b,c=X.shape[1],Y.shape[1],Z.shape[1]
    cols=[]
    for x,y,z in zip(X,Y,Z):
        cols.extend(np.einsum('i,j,k->ijk',u,y,z).ravel() for u in np.eye(a,dtype=np.int64))
        cols.extend(np.einsum('i,j,k->ijk',x,v,z).ravel() for v in np.eye(b,dtype=np.int64))
        cols.extend(np.einsum('i,j,k->ijk',x,y,w).ravel() for w in np.eye(c,dtype=np.int64))
    return np.stack(cols,axis=1)
def tangent(a,b,c,r):
    rng=np.random.default_rng(20261209+10000*a+100*b+c)
    X=rng.integers(0,11,(r,a),dtype=np.int64)
    Y=rng.integers(0,11,(r,b),dtype=np.int64)
    Z=rng.integers(0,11,(r,c),dtype=np.int64)
    return tangent_columns(X,Y,Z)
def cross(a,b,c,r,s):
    rng=np.random.default_rng(20261209+10000*a+100*b+c+19*r+s)
    x=rng.integers(0,11,(r,a),dtype=np.int64)
    y=rng.integers(0,11,(r,b),dtype=np.int64)
    X=rng.integers(0,11,(s,a),dtype=np.int64)
    Z=rng.integers(0,11,(s,c),dtype=np.int64)
    cols=[]
    for t in range(r):
        cols.extend(np.einsum('i,j,k->ijk',x[t],y[t],w).ravel() for w in np.eye(c,dtype=np.int64))
    for t in range(s):
        cols.extend(np.einsum('i,j,k->ijk',X[t],v,Z[t]).ravel() for v in np.eye(b,dtype=np.int64))
    return np.stack(cols,axis=1)
def shared_witness(a,b,upper):
    widths=[2]*(b//2) if b%2==0 else [3]+[2]*((b-3)//2)
    c=b+a-2; rng=np.random.default_rng(190812+a*100+b)
    X=[];Y=[];Z=[];off=0
    for w in widths:
        for _ in range((a*w+1)//2):
            x=rng.integers(0,upper,a,dtype=np.int64)
            y=np.zeros(b,dtype=np.int64)
            y[off:off+w]=rng.integers(0,upper,w,dtype=np.int64)
            z=np.zeros(c,dtype=np.int64)
            z[off:off+w]=rng.integers(0,upper,w,dtype=np.int64)
            z[b:]=rng.integers(0,upper,a-2,dtype=np.int64)
            X.append(x);Y.append(y);Z.append(z)
        off+=w
    return tangent_columns(np.array(X),np.array(Y),np.array(Z))
if __name__=='__main__':
    for dims in [(3,3,4,5),(3,2,3,3),(2,3,2,3,2),(3,3,2,5,3),(3,2,2,3,3)]:
        M=tangent(*dims) if len(dims)==4 else cross(*dims)
        ranks=[rank(M,p) for p in (101,103)]
        print('local',dims,M.shape,ranks)
        assert ranks==[M.shape[0]]*2
    for a,b,c,d,n in [(3,10,15,1,18),(3,12,15,1,20),(4,6,10,3,15),(5,4,6,4,12),(5,6,9,4,18),(7,6,8,6,24)]:
        assert n*(b+c)==a*b*c
        assert 0<=a*b*(c*(a-2)-d*b)<(b+c)**2
        M=tangent(a,b,c+d,n);N=cross(a,b,c,n,n)
        ranks=rank(M),rank(N)
        print('repeat',a,b,c,d,n,M.shape,N.shape,ranks)
        assert ranks==(M.shape[0],N.shape[0])
    for a,b in [(3,5),(3,6),(3,7),(4,4),(4,5),(5,5),(5,6),(6,6),(7,7),(8,9)]:
        for upper,primes in [(11,(101,103)),(1009,(1009,1013))]:
            M=shared_witness(a,b,upper)
            ranks=[rank(M,p) for p in primes]
            print('global',a,b,b+a-2,upper,M.shape,ranks)
            if upper==1009: assert ranks[0]==M.shape[0]
