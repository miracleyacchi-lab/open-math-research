"""Exact finite-field regressions of the projection-span construction."""
import numpy as np
from base import rank, null, rref
from screen import conditions

def matching(owners, forbidden, cols):
    occ={}
    def aug(l,seen):
        for c in cols:
            if c in forbidden[owners[l]] or c in seen: continue
            seen.add(c)
            if c not in occ or aug(occ[c],seen):
                occ[c]=l;return True
        return False
    for l in range(len(owners)):assert aug(l,set())
    return {l:c for c,l in occ.items()}

class Basis:
    def __init__(self):self.rows=[];self.pivs=[]
    def reduce(self,v,p):
        v=np.array(v,dtype=np.int64,copy=True)%p
        for i,w in zip(self.pivs,self.rows):
            if v[i]:v=(v-v[i]*w)%p
        return v
    def add(self,v,p):
        v=self.reduce(v,p);nz=np.flatnonzero(v)
        if not len(nz):return False
        j=int(nz[0]);self.pivs.append(j);self.rows.append(v*pow(int(v[j]),-1,p)%p);return True

def construct(a,b,r,m,ns,p,seed,full=False,shuffle=False):
    assert conditions(a,b,r,m,ns)[2]
    rng=np.random.default_rng(seed);N=m+sum(ns);ds=[(a-n)*(b-n)-(r-n) for n in ns];K=sum(ds)
    G=[list(range(sum(ns[:t]),sum(ns[:t+1]))) for t in range(len(ns))];S=list(range(sum(ns),N));own=np.repeat(np.arange(len(ns)),ds).tolist();ids=[[l for l,t in enumerate(own) if t==u] for u in range(len(ns))]
    P=matching(own,[set(g) for g in G],[j for j in range(b) if j not in S]);assert len(set(P.values()))==K
    edges=[(i,j) for i in range(m) for j in range(m) if i!=j]
    if shuffle:rng.shuffle(edges)
    edges=edges[:K]
    for attempt in range(1,31):
        X=rng.integers(0,p,(N,a),dtype=np.int64);Y=np.eye(b,dtype=np.int64)[:N].copy()
        if not all(rank(X[T+S],p)==len(T)+m for T in G):continue
        AX=[null(X[T],p) for T in G];BY=[null(Y[T],p) for T in G]
        H=[];pivots=[];ok=True
        for l,t in enumerate(own):
            C=AX[t];q=C.shape[1];xs=X[S]@C%p;_,pp=rref(xs,p);R,_=rref(np.hstack([xs[:,pp],np.eye(m,dtype=np.int64)]),p);inv=R[:,m:]
            i,j=edges[l];w=np.zeros(q,dtype=np.int64);w[pp]=inv[:,i];g=C@w%p
            col=P[l];L=C if col>=N else C@null((X[col]@C%p).reshape(1,-1),p)%p
            for _ in range(80):
                f=L@rng.integers(0,p,L.shape[1],dtype=np.int64)%p
                if not np.any(f):continue
                if rank(np.stack([f,g]),p)<2 or any(rank(np.stack([f,v]),p)<2 for v in pivots):continue
                if any(v!=t and col not in T and not np.any(X[T]@f%p) for v,T in enumerate(G)):continue
                break
            else:ok=False;break
            ht=np.zeros((a,b),dtype=np.int64);ht[:,S[j]]=g;ht[:,col]=f;H.append(ht);pivots.append(f)
        if ok:break
    else:raise AssertionError('pivot choice')
    H=np.array(H)
    assert not np.any(np.einsum('ia,lab,ib->il',X,H,Y)%p)
    cross=np.array([[X[S[i]]@ht@Y[S[j]]%p for ht in H] for i,j in edges]);assert np.array_equal(cross,np.eye(K,dtype=np.int64))
    for t,T in enumerate(G):
        U=np.concatenate([(H[:,:,T]).reshape(K,-1),np.einsum('ia,lab->lib',X[T],H).reshape(K,-1)],axis=1)%p
        assert not np.any(U[ids[t]]) and rank(U,p)==K-ds[t]
    Bs=[Basis() for _ in G]
    for t,T in enumerate(G):
        for i in range(N):
            if i not in T: assert Bs[t].add(np.outer(X[i]@AX[t]%p,Y[i]@BY[t]%p).ravel(),p)
    attempts=0
    while len(X)<r:
        attempts+=1;assert attempts<=5000
        x=rng.integers(0,p,a,dtype=np.int64);C=np.einsum('a,lab->lb',x,H)%p
        if rank(C,p)!=K:continue
        U=null(C,p);y=U@rng.integers(0,p,U.shape[1],dtype=np.int64)%p;assert not np.any(C@y%p)
        new=[np.outer(x@ax%p,y@by%p).ravel() for ax,by in zip(AX,BY)]
        if any(not np.any(B.reduce(v,p)) for B,v in zip(Bs,new)):continue
        for B,v in zip(Bs,new):assert B.add(v,p)
        X=np.vstack([X,x]);Y=np.vstack([Y,y])
    W=[];pair=np.einsum('ia,ib->iab',X,Y).reshape(r,a*b)%p;assert rank(pair,p)==r
    for t,T in enumerate(G):
        QX=X@AX[t]%p;QY=Y@BY[t]%p
        Q=np.einsum('ia,ib->iab',QX,QY).reshape(r,-1)%p
        Z=null(Q,p);assert Z.shape[1]==ds[t]
        A=AX[t];B=BY[t];Wt=np.column_stack([(A@Z[:,j].reshape(A.shape[1],B.shape[1])@B.T%p).ravel() for j in range(ds[t])])
        assert rank(np.column_stack([Wt,H[ids[t]].reshape(ds[t],a*b).T]),p)==ds[t]
        assert not np.any(pair@Wt%p)
        if full:
            L=np.vstack([pair]+[np.vstack([np.kron(np.eye(a,dtype=np.int64),Y[i].reshape(1,-1)),np.kron(X[i].reshape(1,-1),np.eye(b,dtype=np.int64))]) for i in T]);assert rank(L,p)==a*b-ds[t]
        W.append(Wt)
    Pcross=np.array([np.outer(X[S[i]],Y[S[j]]).ravel() for i,j in edges])@np.hstack(W)%p;assert rank(Pcross,p)==K
    print(dict(a=a,b=b,r=r,m=m,ns=ns,ds=ds,K=K,p=p,rank=K,added=r-N,attempts=attempts,initial_tries=attempt,beyond_dominance=any(K-d>2*n for d,n in zip(ds,ns)),full_ambient=full,random_edge_choice=shuffle),flush=True)

if __name__=='__main__':
    samples=[(5,9,20,3,[2,2]),(6,10,37,3,[1,1]),(6,10,33,3,[1,2]),(7,12,50,3,[2,2]),(8,12,57,4,[2,2]),(6,12,33,3,[3,3,3]),(4,8,13,2,[2,2])]
    samples=[x for x in samples if conditions(*x)[2]]
    for ns in ([1,1],[2,2],[2,3],[2,2,2],[3,3,3]):
      done=False
      for a in range(4,11):
       for b in range(a,16):
        for m in range(2,a):
         for r in range(m+sum(ns),a*b):
          f=conditions(a,b,r,m,ns)
          if f[2] and not (f[0] or f[1]) and (a,b,r,m,ns) not in samples:
           samples.append((a,b,r,m,ns));done=True;break
         if done:break
        if done:break
       if done:break
    samples.extend([(13,36,203,6,[6,6]),(13,38,216,6,[6,6])])
    print('SAMPLES',samples,flush=True)
    for p in (1009,1013):
        for z,x in enumerate(samples):construct(*x,p,20261203+p+z,full=x[0]*x[1]<=180,shuffle=bool(z%2))
    print('ALL_PROJECTION_SPAN_CHECKS_PASSED',2*len(samples),flush=True)
