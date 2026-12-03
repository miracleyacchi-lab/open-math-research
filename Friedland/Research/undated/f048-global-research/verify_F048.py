"""Exact modular regressions for F048 mixed-pair repair."""
import numpy as np
from numba import njit
@njit(cache=True)
def rr(M,p,iv):
    n,m=M.shape; P=np.empty(min(n,m),np.int64);i=0
    for j in range(m):
        if i==n:break
        k=i
        while k<n and M[k,j]==0:k+=1
        if k==n:continue
        if k!=i:
            for l in range(j,m):M[i,l],M[k,l]=M[k,l],M[i,l]
        v=iv[M[i,j]]
        for l in range(j,m):M[i,l]=M[i,l]*v%p
        for k in range(n):
            if k!=i:
                v=M[k,j]
                if v:
                    for l in range(j,m):M[k,l]=(M[k,l]-v*M[i,l])%p
        P[i]=j;i+=1
    return M,P[:i]
def rref(M,p):return rr(np.array(M,dtype=np.int64,order='C',copy=True)%p,p,np.array([0]+[pow(i,-1,p) for i in range(1,p)],np.int64))
def rank(M,p):return len(rref(M,p)[1])
def null(M,p):
    R,P=rref(M,p);d=R.shape[1];F=np.setdiff1d(np.arange(d),P);B=np.zeros((d,len(F)),np.int64);B[F,np.arange(len(F))]=1;B[P,:]=-R[:len(P),F]%p
    assert np.all(M@B%p==0);return B

def build(sizes,roots,bottom):
    G=[];r=0;c=len(sizes)
    for m in sizes:G.append(list(range(r,r+m)));r+=m
    pure=[[] for _ in G];mixed=[];moves=[]
    for g,I in enumerate(G):
        assert len(I) in (2,3)
        if len(I)==3:
            ds=roots[g];assert len(ds)==1 and g not in ds
            for j in I[1:]:pure[ds[0]].extend([(I[0],j),(j,I[0])])
            moves.append((I[1:],1,ds))
        i,j=I[-2:];ds=bottom[g];assert g not in ds
        if len(ds)==1:pure[ds[0]].extend([(i,j),(j,i)])
        else:mixed.append((ds,i,j,g))
        moves.append(([j],len(I)-1,ds))
    return G,pure,mixed,moves

def small():
    roots={9:(6,),10:(7,)};bottom={i:((i+1)%6,) for i in range(6)}
    bottom.update({6:(8,),7:(8,),8:(4,5),9:(0,1),10:(2,3)})
    return 7,7,build([2]*9+[3]*2,roots,bottom)

def family(t,make=True):
    a,b=14*t,84*t-14;s=a+b-2;L=4*t-1;c=s*L;r=(3*s-1)*L;T=c-L
    assert a<=b<=c<=(a-1)*(b-1) and r*(s+c)==a*b*c and r%2==1 and all(x%2==0 for x in (a,b,c))
    assert r>=a+b and (a-2)//3*((b-3)//3)>=s//2+1 and (a-3)//3*((b-4)//3)>=2
    if not make:return a,b,c,r
    roots={L+j:(L+(j+1)%T,) for j in range(T)};bottom={j:((j+1)%L,) for j in range(L)}
    pairs=[(h,h+1) for h in range(0,c,2)];src=list(range(L,L+c//2));perm=list(range(len(pairs)))
    for i,g in enumerate(src):
        if g in pairs[perm[i]]:
            j=next(j for j in range(len(pairs)) if j!=i and g not in pairs[perm[j]] and src[j] not in pairs[perm[i]])
            perm[i],perm[j]=perm[j],perm[i]
    assert all(g not in pairs[perm[i]] for i,g in enumerate(src))
    for i,g in enumerate(src):bottom[g]=pairs[perm[i]]
    others=list(range(L+c//2,c));assert len(others)==L*(s//2-1)
    for j,g in enumerate(others):bottom[g]=(j//(s//2-1),)
    return a,b,build([2]*L+[3]*T,roots,bottom)

def certificates(a,b,C):
    G,pure,mixed,moves=C;r=sum(map(len,G));c=len(G);src={i:g for g,I in enumerate(G) for i in I};sizes=list(map(len,G));s=a+b-2;d=a*b-r
    by={h:(ds,i,j,g) for ds,i,j,g in mixed for h in ds};assert len(by)==2*len(mixed)
    incoming=[{src[i] for i,j in pure[h]} for h in range(c)]
    for h,(_,i,j,g) in by.items():incoming[h].add(g)
    for h,ih in enumerate(incoming):
        u,v=a-sizes[h],b-sizes[h];D=d-sizes[h]*s+sizes[h]*(sizes[h]-1)
        assert len(pure[h])==D-1 if h in by else len(pure[h])>=max(0,D)
        side=max([sizes[g] for g in ih],default=1)
        assert (u//side)*((v-1)//side)>=len(ih) or (sum(sizes[g] for g in ih)<=u and side<=v-1),(h,u,v,ih)
        assert h not in ih
    P=[]
    for ds,i,j,g in mixed:
        h,k=ds
        if k in incoming[h]:h,k=k,h
        assert k not in incoming[h]
        forbidden=incoming[h]|incoming[k]|{h,k};t=next(t for t in range(c) if t not in forbidden)
        P.append((h,k,i,j,G[t][0]))
    assert r>=a+b
    return P

def ev(x,y):return (x[:,None]*y[None,:]).ravel()
def rows(X,Y,G,pure,h):
    a=X.shape[1];b=Y.shape[1];R=[]
    for t in G[h]:R.extend((np.kron(X[t],np.eye(b,dtype=np.int64)),np.kron(np.eye(a,dtype=np.int64),Y[t])))
    if pure[h]:R.append(np.array([ev(X[i],Y[j]) for i,j in pure[h]],np.int64))
    return np.vstack(R)
def check(a,b,C,p,seed,indices=None):
    G,pure,mixed,moves=C;P=certificates(a,b,C);r=sum(map(len,G));c=len(G)
    rng=np.random.default_rng(seed);X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64);S=(X[:,:,None]*Y[:,None,:]).reshape(r,a*b)%p
    if indices is not None:P=[P[i] for i in indices]
    cache={}
    for h,k,i,j,t in P:
        if t not in cache:cache[t]=null(np.delete(S,t,axis=0),p)
        B=cache[t];assert B.shape[1]==a*b-r+1
        Vs=[B@null(rows(X,Y,G,pure,z)@B%p,p)%p for z in (h,k)]
        assert all(V.shape[1]==2 for V in Vs),(h,k,[V.shape for V in Vs])
        R=np.array([ev(X[i],Y[j]),ev(X[j],Y[i])]);N=[]
        for V in Vs:
            K=R@V%p;assert rank(K,p)==2
            d=(int(K[0,0])*int(K[1,1])-int(K[0,1])*int(K[1,0]))%p
            inv=np.array([[K[1,1],-K[0,1]],[-K[1,0],K[0,0]]],np.int64)*pow(d,-1,p)%p
            W=V@inv%p;assert np.array_equal(R@W%p,np.eye(2,dtype=np.int64));N.append(W)
        assert np.any(N[0]!=N[1]);D=np.vstack([S[t]@W%p for W in N]);assert rank(D,p)==2,(h,k,p)
        block=np.vstack([np.hstack([np.eye(2,dtype=np.int64)]*2),np.r_[D[0],np.zeros(2,np.int64)],np.r_[np.zeros(2,np.int64),D[1]]]);assert rank(block,p)==4
    print(f'PAIRED {a}x{b}x{c} r={r} p={p} checked={len(P)}/{len(mixed)} residual_ranks=2+2 mixed_and_scalar_rank=4',flush=True)
    if indices is None:
        B=null(S,p);paired={z for ds,*_ in mixed for z in ds}
        for h in range(c):
            if h not in paired:assert rank(rows(X,Y,G,pure,h)@B%p,p)==B.shape[1]
        print(f'FULL_LIMIT {a}x{b}x{c} r={r} p={p} rank={a*b*c}/{a*b*c}',flush=True)
    return X,Y

def jac(X,Y,Z,p):
    r,a=X.shape;b=Y.shape[1];c=Z.shape[1];D=a+b+c;J=np.zeros((a,b,c,r*D),np.int64)
    for t,(x,y,z) in enumerate(zip(X,Y,Z)):
        o=t*D
        for i in range(a):J[i,:,:,o+i]=y[:,None]*z[None,:]%p
        for j in range(b):J[:,j,:,o+a+j]=x[:,None]*z[None,:]%p
        for k in range(c):J[:,:,k,o+a+b+k]=x[:,None]*y[None,:]%p
    return J.reshape(a*b*c,r*D)
def direct(p):
    a,b,C=small();G,pure,mixed,moves=C;r=sum(map(len,G));c=len(G);X,Y=check(a,b,C,p,48000+p)
    for eps in (1,2,3,5,7):
        Z=np.zeros((r,c),np.int64)
        for g,I in enumerate(G):Z[I,g]=1
        for I,k,ds in moves:
            for h in ds:Z[I,h]+=pow(eps,k,p)
        Z%=p;J=jac(X,Y,Z,p);rk=rank(J,p)
        if rk==a*b*c:break
    assert rk==a*b*c
    cnt=0
    for I in G:
        for i in I:
            for j in I:
                if i==j:continue
                D=a+b+c;lhs=(J[:,i*D+a:i*D+a+b]@Y[j]-J[:,j*D:j*D+a]@X[i])%p
                rhs=(X[i,:,None,None]*Y[j,None,:,None]*(Z[i]-Z[j])[None,None,:]).ravel()%p
                assert np.array_equal(lhs,rhs);cnt+=1
    print(f'DIRECT {a}x{b}x{c} r={r} p={p} rank={rk}/{a*b*c} eps={eps} cross_identities={cnt}',flush=True)
if __name__=='__main__':
    import sys
    if '--large' in sys.argv:
        a,b,C=family(1);G,_,mixed,_=C;chosen={}
        for j,(ds,*_) in enumerate(mixed):chosen.setdefault(tuple(sorted(len(G[h]) for h in ds)),j)
        for p in (1009,1013):check(a,b,C,p,48100+p,list(chosen.values()))
    else:
        for t in range(1,1001):family(t,False)
        print('1000 family arithmetic checks',flush=True)
        for t in range(1,5):
            a,b,C=family(t);P=certificates(a,b,C);print(f'ROUTING t={t} c={len(C[0])} r={sum(map(len,C[0]))} mixed_pairs={len(P)}',flush=True)
        for p in (1009,1013):direct(p)
        print('ALL_F048_DEFAULT_CHECKS_PASSED',flush=True)
