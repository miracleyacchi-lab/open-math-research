#!/usr/bin/env python3
"""Exact modular regression of the one-axis perturbation and fan-in theorems.
All computations use the original rank-one factors and integer residues.
"""
import numpy as np
from numba import njit
from screen import ceildiv,bound,F
from fanin import fan1,fanperfect,route_example

@njit
def elim(M,p,inv):
    nr,nc=M.shape;r=0
    for j in range(nc):
        if r==nr:break
        k=r
        while k<nr and M[k,j]==0:k+=1
        if k==nr:continue
        if k!=r:
            for l in range(j,nc):M[k,l],M[r,l]=M[r,l],M[k,l]
        v=inv[M[r,j]]
        for l in range(j,nc):M[r,l]=M[r,l]*v%p
        for i in range(r+1,nr):
            v=M[i,j]
            if v:
                for l in range(j,nc):M[i,l]=(M[i,l]-v*M[r,l])%p
        r+=1
    return r

def rank(M,p):
    return int(elim(np.ascontiguousarray(M,dtype=np.int64)%p,p,np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)))

def group_indices(sizes):
    a=0;G=[]
    for m in sizes:
        G.append(list(range(a,a+m)));a+=m
    return G

def cyclic(c,r):
    m,t=divmod(r,c);L=c-t;K=min(t,L);sizes=[m]*L+[m+1]*t
    # one cycle with maximal cross-type transitions
    order=[j for i in range(K) for j in (i,L+i)]+list(range(K,L))+list(range(L+K,c))
    assert len(order)==c and len(set(order))==c
    route={g:order[(i+1)%c] for i,g in enumerate(order)}
    return sizes,route

def route1(a,b,c,r):
    assert fan1(a,b,c,r)
    t=r-c;L=c-t;q=(a-1)*(b-1)+1-r;s=a+b-2
    ks=[ceildiv(max(0,q),2)]*L+[ceildiv(max(0,q-s+2),2)]*t
    slots=[i for i,k in enumerate(ks) for _ in range(k)]
    M={}
    def dfs(j,seen):
        for g in range(L,c):
            if g==slots[j] or g in seen:continue
            seen.add(g)
            if g not in M or dfs(M[g],seen):M[g]=j;return True
        return False
    for j in range(len(slots)):assert dfs(j,set())
    return [1]*L+[2]*t,{g:slots[j] for g,j in M.items()}

def routep(a,b,c,r):
    assert fanperfect(a,b,c,r)
    m,t=divmod(r,c);L=c-t;K=(a+b-2)//(m*(m+1));route={}
    if m>1:
        route.update({g:(g+1)%L for g in range(L)})
    for h in range(L):
        for g in range(L+h*(K-1),L+(h+1)*(K-1)):route[g]=h
    assert t==L*(K-1)
    return [m]*L+[m+1]*t,route

def jac(X,Y,Z,p):
    r,a=X.shape;b=Y.shape[1];c=Z.shape[1];D=a+b+c;J=np.zeros((a,b,c,r*D),np.int64)
    for t,(x,y,z) in enumerate(zip(X,Y,Z)):
        o=t*D
        for i in range(a):J[i,:,:,o+i]=y[:,None]*z[None,:]%p
        for j in range(b):J[:,j,:,o+a+j]=x[:,None]*z[None,:]%p
        for k in range(c):J[:,:,k,o+a+b+k]=x[:,None]*y[None,:]%p
    return J.reshape(a*b*c,r*D)

def make_factors(a,b,sizes,route,p,seed):
    G=group_indices(sizes);r=sum(sizes);c=len(sizes);rng=np.random.default_rng(seed)
    X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
    Z=np.zeros((r,c),np.int64)
    for h,grp in enumerate(G):
        for i,t in enumerate(grp):
            Z[t,h]=1
            if h in route:Z[t,route[h]]=i+1
    return X,Y,Z,G

def residual(X,Y,G,route,h,p):
    r,a=X.shape;b=Y.shape[1];P=(X[:,:,None]*Y[:,None,:]).reshape(r,a*b)
    rows=[P]
    for t in G[h]:
        rows.append(np.kron(X[t],np.eye(b,dtype=np.int64)))
        rows.append(np.kron(np.eye(a,dtype=np.int64),Y[t]))
    for g,tar in route.items():
        if tar!=h:continue
        rows.append((X[G[g],None,:,None]*Y[None,G[g],None,:]).reshape(-1,a*b))
    return a*b-rank(np.vstack(rows),p)

def verify(a,b,c,r,typ,p,seed,full=True):
    if typ=='cycle':sizes,route=cyclic(c,r);target=bound(a,b,c,r)
    elif typ=='fan1':sizes,route=route1(a,b,c,r);target=0
    elif typ=='fanperfect':sizes,route=routep(a,b,c,r);target=0
    assert all(g!=h for g,h in route.items()) and sum(sizes)==r
    for attempt in range(4):
        X,Y,Z,G=make_factors(a,b,sizes,route,p,seed+attempt)
        Ds=[residual(X,Y,G,route,h,p) for h in range(c)]
        if typ=='cycle':assert sum(Ds)>=target
        if sum(Ds)!=target:continue
        # Check actual column identity giving each extra cross evaluation
        if full:
            J=jac(X,Y,Z,p);D=a+b+c;count=0
            for g,h in route.items():
                for i in G[g]:
                    for j in G[g]:
                        if i==j:continue
                        diff=(J[:,i*D+a:i*D+a+b]@Y[j]-J[:,j*D:j*D+a]@X[i])%p
                        scale=(Z[i,h]-Z[j,h])%p
                        rhs=np.zeros((a,b,c),np.int64);rhs[:,:,h]=scale*X[i,:,None]*Y[j,None,:]%p
                        assert np.array_equal(diff,rhs.ravel())
                        count+=1
            rk=rank(J,p);assert rk>=a*b*c-target
            # In equal-group range exact dimension lower/upper coincide.
            if typ=='cycle' and r%c==0 and 2*(r//c)<=min(a,b):assert rk==min(a*b*c,r*(a+b+c-2))
            print(f'ORIGINAL {typ} {a}x{b}x{c} r={r} p={p} residual={sum(Ds)} rank={rk}/{a*b*c} cross_identities={count} attempt={attempt+1}',flush=True)
        else:
            print(f'SLICE_SYSTEMS {typ} {a}x{b}x{c} r={r} p={p} slices={c} corank_sum={sum(Ds)} attempt={attempt+1}',flush=True)
        return
    raise AssertionError((a,b,c,r,typ,p,Ds,target))

def family_rectangles(m,T):
    a,b,c,r,K,L=route_example(m,T);sizes,route=routep(a,b,c,r)
    # Verify explicit coordinate rectangles at a low target; high targets need no incoming cross rows.
    h=0;u=a-m;v=b-m;side=m+1;boxes=[(i,j) for i in range(u//side) for j in range(v//side)]
    incoming=[g for g,j in route.items() if j==h]
    assert len(incoming)==K-int(m==1) and len(boxes)>=len(incoming)
    # only allocate at modest formats; count arithmetically for larger ones
    occupied=set();label_count=0;cross_count=0
    for (i,j),g in zip(boxes,incoming):
        z=sizes[g];cells={(i*side+x,j*side+y) for x in range(z) for y in range(z)}
        assert not occupied.intersection(cells);occupied.update(cells)
        label_count+=z;cross_count+=z*(z-1)
    assert len(occupied)==label_count+cross_count
    assert len(occupied)+(r-m-label_count)==u*v
    assert (a-m-1)*(b-m-1)==r-(m+1)
    print(f'FAMILY_TILING m={m} T={T} format={a}x{b}x{c} r={r} boxes={len(incoming)} cross={cross_count} quotient={u*v}',flush=True)

if __name__=='__main__':
    tests=[(5,6,4,8,'cycle'),(4,5,6,12,'cycle'),(5,6,7,14,'cycle'),(4,5,5,9,'cycle'),(5,7,7,15,'cycle'),(5,5,6,11,'fan1'),(5,7,9,17,'fan1'),(6,7,12,22,'fan1'),(6,6,10,18,'fanperfect')]
    for p in (1009,1013):
        for i,(a,b,c,r,typ) in enumerate(tests):verify(a,b,c,r,typ,p,46000+i)
        for i,(a,b,c,r) in enumerate([(9,13,25,65),(12,14,24,84),(11,15,36,99)]):
            if fanperfect(a,b,c,r):verify(a,b,c,r,'fanperfect',p,46100+i,False)
    for m,T in [(1,1),(1,2),(2,1),(3,1),(4,1),(5,2)]:family_rectangles(m,T)
    print('ALL_EXECUTED_CHECKS_PASSED',flush=True)
