"""Exact GF(1009) reduced tall-extension rank, and integer allocation audit."""
import numpy as np
from collections import Counter
P=1009
def kernel(A):
    A=np.array(A,dtype=np.int64,copy=True)%P
    rows,cols=A.shape
    piv=[]
    for j in range(cols):
        k=len(piv)
        idx=np.flatnonzero(A[k:,j])
        if not len(idx):continue
        i=k+int(idx[0]); A[[i,k]]=A[[k,i]]
        A[k]=A[k]*pow(int(A[k,j]),-1,P)%P
        t=A[:,j].copy(); t[k]=0
        A=(A-t[:,None]*A[k])%P
        piv.append(j)
        if len(piv)==rows: break
    free=[j for j in range(cols) if j not in piv]
    V=np.zeros((cols,len(free)),dtype=np.int64)
    V[free]=np.eye(len(free),dtype=np.int64)
    V[piv]=-A[:len(piv),free]%P
    return V

from math import gcd,ceil
import json,hashlib,heapq

def layout(K,h,s,Y,q,rng):
    groups=[]
    batch=[]
    pair_owner=[]
    newp=0
    used=0
    batch_limit=q//gcd(q,Y)
    while s:
        cnt=min(batch_limit,s); m=ceil(cnt*Y/q)
        triples=list(range(used,used+m)); used+=m
        spills=list(range(newp,newp+cnt)); newp+=cnt
        regs=[]
        for i in triples:
            regs.append(list(range(newp,newp+h)));newp+=h
        slots=[(j,k) for j in spills for k in range(Y)]
        destinations=[]
        for u in range(m):
            v=list(dict.fromkeys(j for j,_ in slots[u*q:(u+1)*q]))
            assert len(v)<=2
            destinations.append(v)
        cls=spills+sum(regs,[])
        groups.append(cls)
        batch.append((triples,regs,destinations,spills))
        s-=cnt
    assert used<=K
    for i in range(used,K):
        regs=list(range(newp,newp+h));newp+=h
        batch.append(([i],[regs],[[]],[]))
        groups.append(regs)
    for attempt in range(1000):
        wait=None
        rank=list(map(int,rng.permutation(len(groups))))
        todo=[(-len(g),rank[i],i) for i,g in enumerate(groups)]
        heapq.heapify(todo)
        loc=[0]*len(groups); seq=[]; which=[]
        while todo:
            k,t,i=heapq.heappop(todo)
            seq.append(groups[i][loc[i]]);which.append(i);loc[i]+=1
            if wait is not None:heapq.heappush(todo,wait)
            wait=(k+1,t,i) if k<-1 else None
        if len(seq)==newp and which[0]!=which[-1]:break
    else: return batch,{j:(j-1)%newp for j in range(newp)}
    pred=dict(zip(seq,seq[-1:]+seq[:-1]))
    assert all(which[i]!=which[i-1] for i in range(len(which)))
    return batch,pred

def verify(a,b,c,Y,seed):
    L=a+b-2; E=2*L+Y; r=a*b-E; q=L%Y
    assert r==(a*b*c+L+c-1)//(L+c)
    assert 4<=a<=b<c<(a-1)*(b-1)
    K=r-2*c; pairs=c-K; sigma=K*L-Y*c
    h=(L-Y-q)//Y;s=pairs-K*h
    assert Y*s<=K*q and pairs>=2
    rng=np.random.default_rng(seed)
    if s>0:
        batch,_ignore=layout(K,h,s,Y,q,rng)
    else:
        batch=[];p0=0
        for i in range(K):
            n=pairs//K+(i<pairs%K)
            batch.append(([i],[list(range(p0,p0+n))],[[]],[]))
            p0+=n
        assert p0==pairs
    pred={i:(i-1)%pairs for i in range(pairs)}
    assert len(pred)==pairs and len({i for g,_,_,_ in batch for i in g})==K
    x=rng.integers(0,P,(r,a));y=rng.integers(0,P,(r,b))
    radial=np.einsum("ri,rj->rij",x,y).reshape(r,a*b)%P
    W=kernel(radial)
    assert W.shape==(a*b,E)
    F=W.reshape(a,b,E)
    xjet=np.einsum("ri,ije->rje",x,F)%P
    yjet=np.einsum("rj,ije->rie",y,F)%P
    jet=np.concatenate((xjet,yjet),axis=1)
    coeff=[]
    for j in range(pairs):
        i=pred[j]
        cut=np.vstack([jet[2*j:2*j+2].reshape(-1,E),(y[i*2+1]@xjet[i*2])%P,(y[i*2]@xjet[i*2+1])%P])
        S=kernel(cut)
        assert S.shape==(E,Y)
        coeff.append(S)
    audit=[]
    for triples,regs,destinations,spills in batch:
        index={j:i for i,j in enumerate(spills)}
        matrices=[]
        for g,reg,dests in zip(triples,regs,destinations):
            a0=2*pairs+3*g
            assert kernel(jet[a0:a0+3].reshape(-1,E)).shape==(E,0)
            hh=len(reg)
            M=np.zeros((3,a+b,E+Y*hh),dtype=np.int64)
            M[:,:,:E]=jet[a0:a0+3]
            for j,t in enumerate(reg):
                C=slice(E+Y*j,E+Y*j+Y)
                M[0,:,C]=-(jet[a0]@coeff[t])%P
                M[1,:,C]=-(j+2)*(jet[a0+1]@coeff[t])%P
            M=M.reshape(-1,E+Y*hh)
            assert kernel(M).shape[1]==0
            if not spills:continue
            H=kernel(M.T).T
            R=np.zeros((3,a+b,len(spills)*Y),dtype=np.int64)
            for pivot,t in enumerate(dests):
                start=Y*index[t]
                R[pivot,:,start:start+Y]=jet[a0+pivot]@coeff[t]%P
            matrices.append(H@R.reshape(-1,len(spills)*Y)%P)
        if spills:
            system=np.concatenate(matrices,axis=0)
            assert kernel(system).shape[1]==0
            audit.append([len(triples),len(spills),*map(int,system.shape),
                          hashlib.sha256(system.astype('<u2').tobytes()).hexdigest()])
    return dict(format=[a,b,c],Y=Y,q=q,sigma=sigma,r=r,K=K,spills=s,seed=seed,batches=audit)
if __name__=='__main__':
    import sys
    from check_complement import missing
    cases=[(*p,4) for p in missing()]
    indices=range(len(cases)) if len(sys.argv)==1 else map(int,sys.argv[1:])
    for j in indices:
        d=cases[j]
        ans=verify(*d,20261215)
        print(json.dumps(ans),flush=True)
