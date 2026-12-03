"""Weighted strip extension and internal donors: exact normalized quotient tests."""
import numpy as np
from base import rank,null,scalar
from verify import groups,projected

def packed(weights,A,B):
    bins=[0]*(A//2)
    for w in sorted(weights,reverse=True):bins[bins.index(min(bins))]+=w
    return max(bins,default=0)<=B

def case(a,b,n,V,edges,src,d,prime,seed):
    """src[e] is either a vertex in range(V), or an external double source."""
    r=(a-n)*(b-n)+n-d
    G=groups([n]*V+[2]*(max(src,default=V-1)-V+1));assert len(set(src))==len(src)
    assert sum(map(len,G))<=r
    M={};near={};own={};deg=[sum(h in e for e in edges) for h in range(V)]
    for g,(h,t) in zip(src,edges):
        assert g not in (h,t)
        i,j=G[g][-2:];near[i]=h;near[j]=t;M[g,len(G[g])-2]=(h,t)
        if g<V:assert n>=3;own[g]={h:i,t:j}
    for h in range(V):
        blocked={h}|set(own.get(h,{}))
        assert all(t not in blocked for e in edges if h in e for t in e if t!=h)
        ws=[1+deg[t]+sum(set(e)=={h,t} for e in edges) for t in range(V) if t not in blocked]
        assert packed(ws,a-n,b-n) and deg[h]<=d
    rng=np.random.default_rng(seed)
    for attempt in range(1,12):
        X=rng.integers(0,prime,(r,a),dtype=np.int64);Y=rng.integers(0,prime,(r,b),dtype=np.int64);U=rng.integers(0,prime,(r,a),dtype=np.int64)
        X0=X.copy()
        for i,t in near.items():X0[i]=X[G[t][0]]
        K=[]
        for h in range(V):
            P,Q=null(X0[G[h]],prime),null(Y[G[h]],prime)
            if P.shape[1]!=a-n or Q.shape[1]!=b-n:break
            Xq,Yq=X0@P%prime,Y@Q%prime;Xm=Xq.copy()
            # h's own marked rows are omitted from scalar evaluation.
            for t,i0 in own.get(h,{}).items():Xm[G[t][0]]=-U[i0]@P%prime
            for i,t in near.items():
                if i in G[h]:continue
                if t==h:Xm[i]=U[i]@P%prime
                elif t in own.get(h,{}):Xm[i]=(U[i]-U[own[h][t]])@P%prime
            H=null(scalar(Xm,Yq)[[i for i in range(r) if i not in G[h]]],prime)
            if H.shape[1]!=d:break
            K.append((Xq,Yq,H))
        if len(K)!=V:continue
        S,cols=projected(G,{},M,K,prime)
        for i,(h,t) in enumerate(edges):
            assert not np.any(S[2*i,h*d:(h+1)*d]);assert not np.any(S[2*i+1,t*d:(t+1)*d])
        if rank(S,prime)!=2*len(edges):continue
        good=[]
        for eps in (1,2,3):
            Xe=X0.copy()
            for i in near:Xe[i]=(X0[i]+eps*U[i])%prime
            T=[]
            for h in range(V):
                P,Q=null(Xe[G[h]],prime),null(Y[G[h]],prime)
                if P.shape[1]!=a-n or Q.shape[1]!=b-n:break
                Xq,Yq=Xe@P%prime,Y@Q%prime;H=null(scalar(Xq,Yq),prime)
                if H.shape[1]!=d:break
                T.append((Xq,Yq,H))
            if len(T)==V and rank(projected(G,{},M,T,prime)[0],prime)==2*len(edges):good.append(eps)
        if good:break
    else:raise AssertionError(('weighted failure',a,b,edges,src,prime))
    print('WEIGHTED',dict(a=a,b=b,r=r,vertices=V,edges=len(edges),internal=sum(g<V for g in src),protected_labels=len(set(sum(G[:V],[]))|set(near)),rank=2*len(edges),deficit=cols,prime=prime,eps=good,attempt=attempt),flush=True)

if __name__=='__main__':
    for p in (1009,1013):
        case(6,12,2,4,[(h,t) for h in range(4) for t in range(h+1,4)],list(range(4,10)),3,p,20261203+p)
        case(8,12,2,6,[(i,(i+1)%6) for i in range(6)],list(range(6,12)),2,p,20261203+p+1)
        for V,b in ((5,10),(6,11),(7,12)):
            case(7,b,3,V,[((g+2)%V,(g+3)%V) for g in range(V)],list(range(V)),2,p,20261203+p+V)
    print('WEIGHTED_DONE',10)
