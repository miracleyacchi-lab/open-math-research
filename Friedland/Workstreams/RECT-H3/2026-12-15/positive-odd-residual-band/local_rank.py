"""Local normalized G13 bridge-side test on true product rows; NOT whole tensor rank."""
import numpy as np
def rank(A,P):
    A=np.array(A,dtype=np.int64,copy=True)%P;r=0
    for j in range(A.shape[1]):
        p=np.flatnonzero(A[r:,j])
        if not len(p):continue
        i=r+int(p[0]);A[[r,i]]=A[[i,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,P)%P
        A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,None,j:])%P
        r+=1
        if r==A.shape[0]:break
    return r
rng=np.random.default_rng(2026121503)
cnt=0
for t in (2,3,4,7,12,16):
    for A,B in ((t+1,t+1),(t+1,t+3)):
        for D in (1,2*t-1,t*(t-1)+1):
            for transpose in (False,True):
                P=1009;N=A*B-D
                # ordinary graph arbitrarily selected directed pairs.
                edges=[(i,j) for i in range(t) for j in range(t) if i!=j]
                rng.shuffle(edges);edges=edges[:D-1]
                if N-1-t-2<0:continue
                for attempt in range(5):
                    x=rng.integers(0,P,(N-1,A),dtype=np.int64);y=rng.integers(0,P,(N-1,B),dtype=np.int64)
                    v=rng.integers(0,P,A if not transpose else B,dtype=np.int64)
                    rows=[np.outer(xx,yy).ravel() for xx,yy in zip(x,y)]
                    rows.extend(np.outer(x[i],y[j]).ravel() for i,j in edges)
                    beta,k=t,t+1
                    if not transpose:rows.extend((np.outer(v,y[beta]).ravel(),np.outer(x[k],y[beta]).ravel()))
                    else:rows.extend((np.outer(x[beta],v).ravel(),np.outer(x[beta],y[k]).ravel()))
                    assert len(rows)==A*B
                    if rank(rows,P)==A*B:
                        cnt+=1;break
                    print("rejected finite sample",t,A,B,D,transpose,attempt,flush=True)
                else:raise AssertionError((t,A,B,D,transpose))
print("G13 actual normalized product-block full ranks",cnt,flush=True)
