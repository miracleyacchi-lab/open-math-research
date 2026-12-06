import numpy as np
from general import flowbound,find,config
from scan import local,global_cap

def rr(A,P):
    A=np.array(A,dtype=np.int64,copy=True)%P; piv=[]
    for j in range(A.shape[1]):
        k=len(piv); z=np.flatnonzero(A[k:,j])
        if not len(z):continue
        i=k+z[0]; A[[k,i]]=A[[i,k]]; A[k]=A[k]*pow(int(A[k,j]),-1,P)%P
        ix=np.flatnonzero(A[:,j]); ix=ix[ix!=k]
        A[ix]=(A[ix]-A[ix,j,None]*A[k])%P; piv.append(j)
        if len(piv)==A.shape[0]:break
    return A,piv

def ker(A,P):
    R,piv=rr(A,P);n=R.shape[1];F=[i for i in range(n) if i not in piv]
    B=np.zeros((n,len(F)),dtype=np.int64);B[F,np.arange(len(F))]=1
    B[piv,:]=-R[:len(piv),F]%P
    return B

def rank(A,P):return len(rr(A,P)[1])
def inv(A,P):
    n=A.shape[0];R,piv=rr(np.hstack((A,np.eye(n,dtype=np.int64))),P);assert piv[:n]==list(range(n));return R[:,n:]

def random_basis(n,rng,P):
    while True:
        A=rng.integers(0,P,(n,n));
        if rank(A,P)==n:return A

def literal_local(a,b,d,n,k,p,P):
    D=a+b-2+d;r=a*b-D;M=p-2
    E,F,C,flow=flowbound(a,b,d,n,k,p,True);Q,masks,rows=C
    rng=np.random.default_rng(3127+a*100000+b*1000+d*10+n+k+p+P)
    # selected distinguished coordinate labels first; extra anchor radials after them
    x=[];y=[]
    e=np.eye(b,dtype=np.int64);fa=np.eye(a,dtype=np.int64)
    for j in range(b):
        xx=np.zeros(a,dtype=np.int64);xx[:p]=rng.integers(0,P,p);x.append(xx);y.append(e[j])
    for j in range(b):
        for _ in range(p-Q[j]-1):
            xx=np.zeros(a,dtype=np.int64);xx[:p]=rng.integers(0,P,p);x.append(xx);y.append(e[j])
    # Generate genuine split-spectrum graph rows on beta=ones, beta kernel basis.
    Z0=np.vstack((np.eye(b-1,dtype=np.int64),-np.ones((1,b-1),dtype=np.int64)))%P
    for l,m in zip(range(p,a),[m for m,q in enumerate(rows) for _ in range(q)]):
        Z=Z0@random_basis(b-1,rng,P)%P
        for j,theta in enumerate(rng.choice(np.arange(1,P),b-1,replace=False)):
            x.append((fa[l]+int(theta)*fa[m])%P);y.append(Z[:,j])
    x=np.array(x);y=np.array(y);assert len(x)==r
    H=ker(np.einsum('ia,ib->iab',x,y).reshape(r,a*b),P);assert H.shape==(a*b,D)
    HM=H.reshape(a,b,D);Ns=[]
    for i in range(n):
        N=ker(np.vstack((np.einsum('a,abd->bd',x[i],HM),np.einsum('b,abd->ad',y[i],HM))),P);assert N.shape==(D,d);Ns.append(N)
    G=rng.integers(0,P,(k,n));assert rank(G,P)==k
    J=np.hstack([np.kron(G[:,i,None],Ns[i]) for i in range(n)])
    corank=n*d-rank(J,P);assert corank<=E-F,(a,b,d,n,k,p,P,corank,E,F)
    if d==M*(b-1):
        # compare exact uniform formula for selected p, n, k; generic witness
        assert corank==local(a,b,p,n,k),(corank,local(a,b,p,n,k))
    print(f'literal local GF{P} {(a,b,d,n,k,p)}: corank={corank}, routed bound={E-F}, base kernel={E}, recovered={F}',flush=True)

def global_literal(a,b,c,p,P):
    S=a+b-2;r=(a*b*c+S+c-1)//(S+c);D=a*b-r;d=D-S;k=r-c
    from math import gcd
    g=gcd(D,d);n=D//g;kk=d//g;assert r%n==0 and k==r//n*kk
    assert flowbound(a,b,d,n,kk,p)==0
    rng=np.random.default_rng(6391+a*1000+b*100+c+P)
    x=rng.integers(0,P,(r,a));y=rng.integers(0,P,(r,b));H=ker(np.einsum('ia,ib->iab',x,y).reshape(r,a*b),P);assert H.shape==(a*b,D)
    HM=H.reshape(a,b,D);G=np.zeros((k,r),dtype=np.int64)
    for z in range(r//n):G[z*kk:(z+1)*kk,z*n:(z+1)*n]=rng.integers(0,P,(kk,n))
    assert rank(G,P)==k;minrank=n*d
    for z in range(r//n):
        Ns=[]
        for i in range(z*n,(z+1)*n):
            N=ker(np.vstack((np.einsum('a,abd->bd',x[i],HM),np.einsum('b,abd->ad',y[i],HM))),P);assert N.shape==(D,d);Ns.append(N)
        for attempt in range(12):
            J=np.hstack([np.kron(G[z*kk:(z+1)*kk,z*n+i,None],Ns[i]) for i in range(n)])
            rk=rank(J,P)
            if rk==n*d:break
            print(f"finite-field sampled rank drop GF{P} {(a,b,c)} block={z} attempt={attempt} rank={rk}/{n*d}; retry G",flush=True)
            G[z*kk:(z+1)*kk,z*n:(z+1)*n]=rng.integers(0,P,(kk,n))
        assert rk==n*d;minrank=min(minrank,rk)
    # Construct actual original third factors as kernel of G and compute full literal Jacobian for small cases.
    literal='not run'
    if a*b*c<=1800:
        Z=ker(G,P).T;assert Z.shape==(c,r)
        J=[]
        for i in range(r):
            J.extend([np.einsum('a,b,c->abc',v,y[i],Z[:,i]).ravel() for v in np.eye(a,dtype=np.int64)])
            J.extend([np.einsum('a,b,c->abc',x[i],v,Z[:,i]).ravel() for v in np.eye(b,dtype=np.int64)])
            J.extend([np.einsum('a,b,c->abc',x[i],y[i],v).ravel() for v in np.eye(c,dtype=np.int64)])
        rk=rank(np.array(J),P);assert rk==a*b*c;literal=f'{rk}/{a*b*c}'
    print(f'global GF{P} {(a,b,c)} r={r} d={d} period={n}:{kk} blocks={r//n} min block rank={minrank}/{n*d} literal={literal}',flush=True)

if __name__=='__main__':
    for P in (1009,1013):
        for case in [(6,6,10,2,1,4),(6,6,10,4,2,4),(7,11,20,9,5,4),(8,10,24,5,3,5),(8,12,30,8,5,5),(9,15,33,5,3,5),(10,14,55,7,5,7),(10,16,56,10,7,6),(11,15,64,11,8,7),(6,9,14,5,3,4),(12,13,36,9,5,5),(12,13,44,9,5,6)]:
            if config(case[0],case[1],case[2],case[3],case[5]) is not None:literal_local(*case,P)
        for case in [(8,10,16,5),(8,12,18,5),(8,15,24,5),(9,15,32,5),(10,14,18,7)]:global_literal(*case,P)
