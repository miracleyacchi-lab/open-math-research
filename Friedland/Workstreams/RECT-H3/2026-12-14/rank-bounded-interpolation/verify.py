import numpy as np
P=1009
rng=np.random.default_rng(20261214)
def bounds(a,b,d,n):
    m=1
    while m<min(a,d) and m*(a+d-m)<=n:m+=1
    q=a*d-n
    p=max(0,(a-1)*(d-1)-n+1)
    N=(b-n)*(max(q,m) if q else 0)+n*(max(p,m) if p else 0)
    return (N+m-1)//m,m,p,q
def rank(A):
    A=np.array(A,dtype=np.int64)%P
    nr,nc=A.shape;k=0
    for j in range(nc):
        if k==nr:break
        nz=np.flatnonzero(A[k:,j])
        if not len(nz):continue
        p=k+int(nz[0]);A[[k,p]]=A[[p,k]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,P)%P
        if k+1<nr:A[k+1:,j:]=(A[k+1:,j:]-A[k+1:,j,None]*A[k,j:])%P
        k+=1
    return k
def rand(n):return rng.integers(0,P,n,dtype=np.int64)
def jac(a,b,d,n,t):
    A,B,C=(np.eye(k,dtype=np.int64) for k in (a,b,d))
    col=[]
    def add(x,y,z):col.append(np.einsum('i,j,k->ijk',x,y,z).ravel())
    for i in range(n):
        x,y,z=rand(a),B[i],rand(d)
        for u in A:add(u,y,z)
        for v in B:add(x,v,z)
        for w in C:add(x,y,w)
    for _ in range(t):
        x,y=rand(a),rand(b)
        for w in C:add(x,y,w)
    return np.array(col,dtype=np.int64).T
if __name__=='__main__':
    cases=[(4,9,2,5),(5,10,2,6),(5,10,2,7),(5,10,2,9),(5,10,2,10),
           (5,8,3,7),(6,13,3,10),(6,15,3,14),(7,20,3,16),
           (8,30,4,27),(9,33,4,30),(6,10,4,8),(4,11,5,10)]
    for a,b,d,n in cases:
        t,m,p,q=bounds(a,b,d,n)
        J=jac(a,b,d,n,t);got=rank(J)
        assert got==a*b*d,(a,b,d,n,t,m,got)
        prev=None
        if m==d and t:
            prev=rank(J[:,:-d]);assert prev<a*b*d
        print((a,b,d,n),m,p,q,t,got,a*b*d,prev)
