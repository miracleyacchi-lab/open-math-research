import sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g43'),str(base/'../rectangular-diagonal-pools-and-pair-splits')]
from check import *
from math import ceil
from collections import Counter

def partition(K,d,r):
    if K<3 or r<1 or (K*d-r)%2:return
    if r<d:
        return [r], [3 if K%2 else 4]
    if d%2 or d<4 or r%2:return
    p=ceil(r/(d-2))
    if 3*p>K or K-3*p==1:return
    vals=[d-2]*(p-1)+[r-(p-1)*(d-2)]
    assert vals[-1]>0 and vals[-1]<=d-2
    return vals,[3]*p

def coordinate(B,K,d,r,M,seed,ordinary_extra=0):
    ps=partition(K,d,r)
    if ps is None:return
    vals,blocks=ps;p=len(vals);n=(K*d-r)//2
    assert B>=K and n>=M and M>=r+p
    rng=np.random.default_rng(seed)
    edges=[];weights=[];marked=[];at=0
    def edge(a,b,num):
        assert num>=0
        idx=len(edges);edges.append((a,b));weights.append(num);return idx
    for ra,sz in zip(vals,blocks):
        if sz==3:
            assert (d-ra)%2==0
            m0=edge(at,at+1,(d-ra)//2);edge(at+1,at+2,(d+ra)//2);edge(at+2,at,(d-ra)//2)
        else:
            assert sz==4 and ra%2==0
            m0=edge(at,at+1,d-ra);edge(at+1,at+2,ra//2);edge(at+1,at+3,ra//2);edge(at+2,at+3,d-ra//2)
        marked.append((at,ra,m0));at+=sz
    if (K-at)%2:
        assert d%2==0 and K-at>=3
        edge(at,at+1,d//2);edge(at+1,at+2,d//2);edge(at+2,at,d//2);at+=3
    for j in range(at,K,2):edge(j,j+1,d)
    assert len(edges)<=K<=B and sum(weights)==n
    slots=[i for i,c in enumerate(weights) for _ in range(c)]
    marker_edges=[]
    for _,_,m0 in marked:slots.remove(m0);marker_edges.append(m0)
    deficits={k:ra for k,ra,_ in marked}
    eligible=[i for i in slots if not(set(edges[i])&deficits.keys())]
    assert len(eligible)>=r
    chosen=eligible[:r]
    for i in chosen:slots.remove(i)
    assignments=chosen+marker_edges+slots
    assert len(assignments)==n
    # selected and marker labels all in actual source (M); other labels arbitrary
    P1=np.zeros((K,B),dtype=np.int64);P2=P1.copy()
    for j,(a,b) in enumerate(edges):P1[a,j]=1;P2[b,j]=1
    Y=np.eye(B,dtype=np.int64)[:,assignments];Z=rng.integers(P,size=(n,d),dtype=np.int64)
    for i,ed in enumerate(assignments):
        a,b=edges[ed]
        for k in (a,b):
            if k in deficits:Z[i,d-deficits[k]:]=0
    # ordinary coordinate ranks and actual derivative residual rank
    co=[[] for _ in range(K)]
    for i,ed in enumerate(assignments):
        a,b=edges[ed];co[a].append(i);co[b].append(i)
    if any(rank(Z[inds])!=d-deficits.get(k,0) for k,inds in enumerate(co)):return
    # generic selected z in full d, actual Cauchy residual: every deficit in last ra coordinates
    tt=np.arange(1,n+1)%P;assert n<P
    ds=[]
    for i in range(r):
        ds.append(np.concatenate([Z[i,d-ra:]*pow(int(tt[r+j]-tt[i])%P,-1,P)%P for j,(_,ra,_) in enumerate(marked)]))
    if rank(ds)!=r:return
    # independently replay Cauchy block determinant with one extra-coordinate slot per group
    coords=[];Z0=np.zeros((r,d),dtype=np.int64)
    for l in range(d):
        active=[j for j,ra in enumerate(vals) if l>=d-ra]
        for j in active:coords.append(l)
    assert len(coords)==r
    for i,l in enumerate(coords):Z0[i,l]=1
    ds0=[np.concatenate([Z0[i,d-ra:]*pow(int(tt[r+j]-tt[i])%P,-1,P)%P for j,(_,ra,_) in enumerate(marked)]) for i in range(r)]
    assert rank(ds0)==r
    return p,n

def generic(B,K,d,r,M,seed):
    vals,_=partition(K,d,r);p=len(vals);n=(K*d-r)//2
    rng=np.random.default_rng(seed);Q=quotient(B,2*B-K,rng);Y=rng.integers(P,size=(B,M),dtype=np.int64);W=kernel(Y)
    if W.shape[1]<=0:return
    w=W@rng.integers(P,size=(W.shape[1],1),dtype=np.int64)%P
    if np.any(w[r:r+p]==0):return
    Y2=rng.integers(P,size=(B,n-M),dtype=np.int64)
    Z=rng.integers(P,size=(n,d),dtype=np.int64);tt=np.arange(1,M+1);V=np.zeros((M,2),dtype=np.int64);V[r:r+p,0]=1
    rows=[];ds=[]
    for i in range(M):
        v=partial(Y,tt,w,np.eye(1,dtype=np.int64),Q,V,i)
        rows.extend(np.outer(x,Z[i]).ravel()%P for x in v[:2])
        if i<r:
            vv=sum((w[r+j,0]*pow(int(tt[r+j]-tt[i])%P,-1,P)%P*(Q[0]@Y[:,r+j]%P))%P for j in range(p))%P
            assert np.array_equal(vv,v[2])
            ds.append(np.outer(v[2],Z[i]).ravel()%P)
    for i in range(n-M):
        rows.extend(np.outer(q@Y2[:,i]%P,Z[M+i]).ravel()%P for q in Q)
    if rank(rows)!=2*n or rank(rows+ds)!=K*d:return
    return p

if __name__=='__main__':
    co=Counter();retry=0;rng=np.random.default_rng(44)
    for K in range(3,31):
      for d in (3,4,5,6,8,12,16):
       for r in range(1,min(K*d//2,35)):
        ps=partition(K,d,r)
        if ps is None:continue
        p=len(ps[0]);n=(K*d-r)//2;B=K+2;M=max(B+1,r+p)
        if n<M or n>=P:continue
        for a in range(12):
            z=coordinate(B,K,d,r,M,int(rng.integers(2**31)))
            if z:break
            retry+=1
        assert z,(K,d,r,M)
        co['coordinate']+=1;co['multimarker']+=p>1
        if K<=12 and d<=8 and (r==1 or p>1 or r==d-2):
            for a in range(12):
                z=generic(B,K,d,r,M,int(rng.integers(2**31)))
                if z:break
                retry+=1
            assert z,(B,K,d,r,M)
            co['generic']+=1
    print('local rectangular Cauchy marker tests',dict(co),'retries',retry,flush=True)
