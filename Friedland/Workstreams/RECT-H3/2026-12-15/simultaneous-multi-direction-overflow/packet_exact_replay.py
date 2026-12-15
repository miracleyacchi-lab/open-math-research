"""Exact replays of actual pair packet routing and triple common extensions."""
import hashlib,json
import numpy as np
from batched_exact_replay import P,kernel

def verify(a,b,c,Y,seed):
    L=a+b-2;E=2*L+Y;r=a*b-E;u,v=divmod(L,Y)
    assert 4<=a<=b<c<(a-1)*(b-1) and r==(a*b*c+L+c-1)//(L+c)
    K=r-2*c; pairs=c-K; j=c-K*u; sigma=K*v-Y*j
    assert j>0 and sigma>=0
    groups=[]
    n=0
    for i in range(K):
        size=u-(i>=j);groups.append(list(range(n,n+size)));n+=size
    assert n==pairs
    successor={}
    for g in groups:
        successor.update(zip(g,g[1:]+g[:1]))
    high_slots=[p for i in range(j) for p in groups[i][:(Y-v)//2]]
    low_donors=[p for i in range(j,K) for p in groups[i][:(v+1)//2]]
    for src,dst in zip(low_donors,high_slots):
        successor[src]=dst
    assert len(low_donors)>=len(high_slots)
    pred=[[] for _ in range(pairs)]
    for src,dst in successor.items():pred[dst].append(src)
    dims=[Y+2-2*len(p) for p in pred]
    diffs=[L-Y-sum(dims[p] for p in g) for g in groups]
    assert min(diffs)>=-1 and sum(diffs)==sigma
    deficits=[i for i in range(K) if diffs[i]==-1]
    supply=[i for i in range(K) for _ in range(max(0,diffs[i]))]
    assert len(deficits)<=len(supply)
    moves=[[] for _ in range(K)]
    for i,h in zip(supply,deficits):
        tgt=next(p for p in groups[h] if len(pred[p])==1 and pred[p][0] in groups[h])
        moves[i].append(tgt)
    rng=np.random.default_rng(seed)
    x=rng.integers(0,P,(r,a));y=rng.integers(0,P,(r,b))
    W=kernel(np.einsum("ri,rj->rij",x,y).reshape(r,a*b)%P)
    assert W.shape==(a*b,E)
    F=W.reshape(a,b,E)
    xjet=np.einsum("ri,ije->rje",x,F)%P
    yjet=np.einsum("rj,ije->rie",y,F)%P
    jet=np.concatenate((xjet,yjet),axis=1)
    normals=[]
    for p in range(pairs):
        rows=[jet[2*p:2*p+2].reshape(-1,E)]
        for i in pred[p]:
            rows.extend([(y[2*i+1]@xjet[2*i])%P,(y[2*i]@xjet[2*i+1])%P])
        N=kernel(np.vstack(rows))
        assert N.shape==(E,dims[p])
        normals.append(N)
    starts=np.concatenate(([0],np.cumsum(dims))); domain=int(starts[-1])
    equations=[]
    for i,g in enumerate(groups):
        t0=2*pairs+3*i
        S=jet[t0:t0+3].reshape(-1,E)
        assert kernel(S).shape==(E,0)
        H=kernel(S.T).T
        m=np.zeros((3,a+b,domain),dtype=np.int64)
        for z,p in enumerate(g):
            C=slice(starts[p],starts[p+1])
            if i in deficits and len(pred[p])==1 and pred[p][0] in g:
                mask=rng.integers(1,P,size=2)
                for q in (0,1):m[q,:,C]=(int(mask[q])*(jet[t0+q]@normals[p]))%P
            else:
                q=z%2
                m[q,:,C]=jet[t0+q]@normals[p]%P
        for p in moves[i]:
            C=slice(starts[p],starts[p+1])
            m[0,:,C]=jet[t0]@normals[p]%P
        equations.append(H@m.reshape(-1,domain)%P)
    A=np.concatenate(equations,axis=0)
    assert kernel(A).shape[1]==0
    return dict(format=[a,b,c],Y=Y,sigma=sigma,v=v,packets=len(high_slots),deficits=len(deficits),
        former_small_deficits=sum(i>=j for i in deficits),seed=seed,rank=domain,shape=A.shape,
        sha256=hashlib.sha256(A.astype('<u2').tobytes()).hexdigest())

if __name__=='__main__':
    for d in [(8,56,155,4),(9,76,249,5)]:
        for seed in range(20261215,20261225):
            try:
                res=verify(*d,seed)
                break
            except AssertionError as exc:last=exc
        else:raise AssertionError((d,last))
        print(json.dumps(res),flush=True)
