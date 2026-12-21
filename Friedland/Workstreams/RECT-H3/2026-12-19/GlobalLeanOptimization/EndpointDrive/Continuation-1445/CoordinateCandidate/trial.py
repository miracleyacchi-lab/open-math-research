"""Bounded deterministic mod-1009 research trial; not a Lean certificate."""
from pathlib import Path
from hashlib import sha256
from time import perf_counter
import json, sys
import numpy as np
p=1009
root=Path(__file__).resolve().parents[2]
def rref(M, cols=None):
    A=M.copy()%p; m,n=A.shape; js=[]
    for c in range(n if cols is None else cols):
        k=len(js)
        if k==m: break
        t=np.flatnonzero(A[k:,c])
        if not t.size: continue
        t=k+t[0]
        A[[k,t]]=A[[t,k]]
        A[k,c:]=A[k,c:] * pow(int(A[k,c]),-1,p)%p
        v=A[:,c].copy();v[k]=0
        A[:,c:]=(A[:,c:]-np.outer(v,A[k,c:]))%p
        js.append(c)
    return A,np.array(js,dtype=int)
def kernel(M):
    R,J=rref(M)
    F=np.setdiff1d(np.arange(M.shape[1]),J)
    N=np.zeros((M.shape[1],len(F)),dtype=np.int64)
    N[F]=np.eye(len(F),dtype=np.int64)
    N[J]=-R[:len(J),F]%p
    assert not (M@N%p).any()
    return N,J,F
def connected(rows,cols,W):
    S={0}
    while True:
        T=S|{b+rows for a,b in W if a in S}|{a for a,b in W if b+rows in S}
        if S==T:return len(S)==rows+cols
        S=T
def support(rows,cols,n,seed):
    rng=np.random.default_rng(seed)
    order=rng.permutation(cols)
    # Cyclic assignment with randomized row labels at every complete pass.
    slots=np.concatenate([rng.permutation(rows) for _ in range((n+rows-1)//rows)])
    W=set()
    q=0
    for k,j in enumerate(order):
        for _ in range(n//cols + (k<n%cols)):
            available=set(range(rows))-{i for i,c in W if c==j}
            i=int(slots[q]); q+=1
            if i not in available:
                degree={z:sum(x==z for x,_ in W) for z in available}
                i=min(available,key=lambda z:(degree[z],z))
            W.add((i,int(j)))
    return sorted(W)
def calculate(name, seeds):
    d8=name=='D8'
    z=root/('h3-publish-1353/D8Gale/gale-actual-reuse-cert.npz' if d8 else 'h3-publish-1422/BAND/Numeric/pilot-gale.npz')
    S=np.load(z,allow_pickle=False)
    X,Y=(S['raw_x'],S['raw_y']) if d8 else (S['x'],S['y'])
    X,Y=X.astype(np.int64),Y.astype(np.int64)
    labels=S['labels8' if d8 else 'labels'].astype(int)
    L=S['relation8' if d8 else 'L'].astype(np.int64)
    small=(list(range(8))+list(range(8,14))) if d8 else None
    if d8:
        L2=S['relation2'].astype(np.int64)
        assert len(small)==14 and list(labels[small])==list(range(375,383))+list(range(6))
    n,a=X.shape; b=Y.shape[1]; E=a*b-n; q=len(labels)
    assert len(set(labels))==q
    print(json.dumps(dict(name=name,input_sha256=sha256(z.read_bytes()).hexdigest(),
                          labels=labels.tolist(),roster=n)),flush=True)
    for seed in seeds:
        t=perf_counter(); W=support(a,b,q+E,seed)
        if not connected(a,b,W):
            print(json.dumps(dict(seed=seed,connected=False)));continue
        ii,jj=map(np.array,zip(*W))
        # Outside W, every coordinate is killed by one *actual* nonmark pair evaluation.
        ext=sorted(set(np.ndindex(a,b))-set(W))
        nonmarks=sorted(set(range(n))-set(labels))
        assert len(ext)==len(nonmarks)
        A=X[labels][:,ii]*Y[labels][:,jj]%p
        N,J,F=kernel(A)
        ranks=[]; H=[]; full=[]; As=[]
        for tmark in labels:
            C0=(ii[None,:]==np.arange(a)[:,None])*Y[tmark,jj]
            C1=(jj[None,:]==np.arange(b)[:,None])*X[tmark,ii]
            C=np.concatenate([C0[1:],C1[1:]],axis=0)@N % p
            Hq,Js,_=kernel(C)
            ranks.append(len(Js));H.append(Hq);As.append(C)
        want=a+b-2
        log=dict(seed=seed,connected=True,pair_rank=len(J),pair_shape=list(A.shape),arm_min=min(ranks),arm_max=max(ranks),arms_ok=sum(v==want for v in ranks),arms=q)
        if len(J)==q and all(v==want for v in ranks):
            def mixing(M,inds):
                return np.concatenate([np.einsum('d,ik->dik',M[:,j],H[t]).reshape(M.shape[0]*E,-1) for j,t in enumerate(inds)],axis=1)%p
            blocks=[mixing(L,range(q))]
            if d8: blocks.append(mixing(L2,small))
            reduced=[(list(B.shape),len(rref(B)[1])) for B in blocks]
            log['reduced']=reduced
            if all(shape[1]==r for shape,r in reduced):
                kw=dict(W=np.array(W),nonmark_labels=np.array(nonmarks),coordinates=np.array(ext),mark_labels=labels,mark_x=X[labels],mark_y=Y[labels],pair=A,pair_N=N,pair_pivots=J,pair_free=F,arms=np.array(As),local_H=np.array(H),L=L,large=blocks[0])
                if d8:kw.update(L2=L2,small=blocks[1],small_mark_positions=np.array(small))
                np.savez_compressed(Path(__file__).with_name(name+'-coordinate-seed'+str(seed)+'.npz'),**kw)
                log['found']=True
        log['seconds']=round(perf_counter()-t,6)
        print(json.dumps(log),flush=True)
        if log.get('found'):return
if __name__=='__main__':
    for name in ('D8','BAND'): calculate(name,range(1,5))
