"""Exact integer finite-field checks of forest tangent constructions."""
import numpy as np

def expected(a,b,c):
    d=a+b+c-2
    return (a*b*c+d-1)//d

def rank(A,p):
    A=np.array(A,dtype=np.int64)%p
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

def slots(a,b,r):
    p=(a-1)*b-r
    assert 1<=p<=b
    t,u=divmod(b,p)
    groups=[]; offset=0
    for i in range(p):
        n=t+(i<u)
        group=[(v,) for v in range(offset,offset+n) for _ in range(a-2)]
        group += [(v,v+1) for v in range(offset,offset+n-1)]
        assert len(group)==(a-1)*n-1
        groups.append(group); offset+=n
    assert sum(map(len,groups))==r
    return groups

def gate(a,b,c,r):
    p=(a-1)*b-r; q=r-c
    return 1<=p<=b and q>=0 and (q+a-1)*(b//p)>=c+1

def witness(a,b,c,r):
    assert gate(a,b,c,r)
    rng=np.random.default_rng(271828+a*100000+b*100+c)
    positions=[s for g in slots(a,b,r) for s in g]
    order=rng.permutation(r)
    X=rng.integers(0,1009,(r,a),dtype=np.int64)
    Y=np.zeros((r,b),dtype=np.int64)
    Z=np.zeros((r,c),dtype=np.int64)
    for i,t in enumerate(order):
        Y[t,list(positions[i])]=1
    for t in range(c): Z[t,t]=1
    Z[c:]=rng.integers(0,1009,(r-c,c),dtype=np.int64)
    return X,Y,Z

def tangent(X,Y,Z):
    a,b,c=X.shape[1],Y.shape[1],Z.shape[1]
    cols=[]
    for x,y,z in zip(X,Y,Z):
        cols.extend(np.einsum('i,j,k->ijk',u,y,z).ravel() for u in np.eye(a,dtype=np.int64))
        cols.extend(np.einsum('i,j,k->ijk',x,v,z).ravel() for v in np.eye(b,dtype=np.int64))
        cols.extend(np.einsum('i,j,k->ijk',x,y,w).ravel() for w in np.eye(c,dtype=np.int64))
    return np.stack(cols,axis=1)

def arithmetic():
    count=0
    for s in range(3,1001):
        p=(s+2)//3; delta=3*(p+1)-(s+2)
        b0=max(s+1,(p+1)*(s-1)//delta+1)
        for b in [b0,b0+1,b0+19,b0+1000000]:
            c=2*b-s; r=expected(3,b,c)
            assert 5<=b<c<2*(b-1) and 2*b-r==p and gate(3,b,c,r)
            count+=1
    for k in range(1,1001):
        s=4*k+1; b0=max(4,s+1,(k+2)*(4*k-1)+1)
        for b in [b0,b0+1,b0+19,b0+1000000]:
            c=3*b-s; r=expected(4,b,c)
            assert 4<=b<c<3*(b-1) and 3*b-r==k+1 and gate(4,b,c,r)
            count+=1
    print('arithmetic',count,flush=True)

if __name__=='__main__':
    arithmetic()
    candidates=[(3,5,7),(3,6,9),(3,8,12),(3,10,16),(3,11,18),(3,13,19),(3,15,25),(4,5,10),(4,6,13),(4,8,19),(4,10,25),(4,13,30),(5,5,15),(5,6,19),(6,6,25)]
    for a,b,c in candidates:
        r=expected(a,b,c)
        if not gate(a,b,c,r):
            print('gate fails',a,b,c,r,flush=True);continue
        M=tangent(*witness(a,b,c,r))
        rr=[rank(M,p) for p in (1009,1013)]
        print('rank',a,b,c,r,M.shape,rr,flush=True)
        assert max(rr)==a*b*c

def block_gate(a,b,r,k,h):
    p=(a-1)*b-r
    if not(1<=p<=b and 1<=k and 0<=h and k+h<=r): return False
    t,u=divmod(b,p)
    return (h+a-1)*t-1>=k and (p-u)*max(0,k-h*t)+u*max(0,k-h*(t+1))<=k+h

def local_witness(a,b,r,k,h):
    assert block_gate(a,b,r,k,h)
    rng=np.random.default_rng(314159+a*10000+b*100+r*3+k*13+h)
    groups=slots(a,b,r)
    counts=[max(0,k-h*( (len(g)+1)//(a-1))) for g in groups]
    assert sum(counts)<=k+h
    rest=k+h-sum(counts)
    for i,g in enumerate(groups):
        add=min(rest,len(g)-counts[i]);counts[i]+=add;rest-=add
    assert rest==0
    own=list(rng.permutation(k+h)); ext=list(range(k+h,r));
    X=rng.integers(0,1009,(r,a),dtype=np.int64);Y=np.zeros((r,b),dtype=np.int64);Z=np.zeros((k+h,k),dtype=np.int64)
    for g,n in zip(groups,counts):
        perm=rng.permutation(len(g)); inds=[own.pop() for _ in range(n)]+[ext.pop() for _ in range(len(g)-n)]
        for i,j in zip(inds,perm):Y[i,list(g[j])]=1
    assert not own and not ext
    Z[:k]=np.eye(k,dtype=np.int64); Z[k:]=rng.integers(0,1009,(h,k),dtype=np.int64)
    M=tangent(X[:k+h],Y[:k+h],Z)
    if r>k+h:
        N=np.stack([np.einsum('i,j,l->ijl',x,y,w).ravel() for x,y in zip(X[k+h:],Y[k+h:]) for w in np.eye(k,dtype=np.int64)],axis=1)
        M=np.concatenate([M,N],axis=1)
    return M

def find_partition(a,b,c,r):
    from functools import lru_cache
    q=r-c
    if q<0:return None
    if block_gate(a,b,r,c,q):return ((c,q),)
    if q==0:return None
    opts=[(k,h) for h in range(q+1) for k in range(1,c+1) if block_gate(a,b,r,k,h)]
    opts.sort(key=lambda x:(sum(x),x[0]),reverse=True)
    @lru_cache(None)
    def f(K,H):
        if K==0:return () if H==0 else None
        if K<0 or H<0:return None
        for k,h in opts:
            if k<=K and h<=H:
                v=f(K-k,H-h)
                if v is not None:return ((k,h),)+v
        return None
    return f(c,q)

def extra_checks():
    # Balanced slots use both vertex and edge labels; many tests use external radial labels.
    cases=[(3,14,22,5,2),(3,20,33,6,2),(3,8,13,2,1),(3,13,23,4,1),(3,10,18,7,2),(4,10,28,5,1),(4,13,37,8,1),(4,12,34,6,1),(5,8,30,7,1),(5,8,31,5,1),(6,8,39,7,1)]
    for a,b,r,k,h in cases:
        if not block_gate(a,b,r,k,h):print('local gate fails',a,b,r,k,h);continue
        M=local_witness(a,b,r,k,h);rr=[rank(M,p) for p in (1009,1013)]
        print('local rank',a,b,r,k,h,M.shape,rr,flush=True); assert max(rr)==a*b*k
    covered=total=0; misses=[]; example=[]
    for b in range(5,41):
        for c in range(b+1,2*b-2):
            r=expected(3,b,c);total+=1
            part=find_partition(3,b,c,r)
            if part is None:part=find_partition(3,c,b,r)
            if part is not None or c==b+1: covered+=1
            else:misses.append((b,c,r))
            if part is not None and len(part)>1 and len(example)<10:example.append((b,c,r,part))
    print('H2 finite coverage',covered,total,'outside',len(misses),'first misses',misses[:10],'partition examples',example,flush=True)

if __name__=='__main__': extra_checks()
