import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np
import sys,json
p=1009
inv=[0]+[pow(i,-1,p) for i in range(1,p)]
def reduce(A,ker=True):
    # Panel Gaussian elimination over F_1009; only integers exactly represented by float64.
    m,n=A.shape
    assert max(m,n)<=20000 and A.dtype==np.float64
    M=np.hstack((A,np.eye(m))) if ker else A.copy()
    piv=[]; r=0
    for j in range(0,n,48):
        if r==m:break
        w=min(n-j,48)
        small=M[r:,j:j+w].copy()
        perm=np.arange(m-r)
        steps=[]
        h=0
        for l in range(w):
            col=small[h:,l]%p
            ids=np.flatnonzero(col)
            if not ids.size:continue
            i=h+ids[0]
            small[[i,h]]=small[[h,i]]
            perm[[i,h]]=perm[[h,i]]
            steps.append((l,inv[int(small[h,l]%p)]))
            small[h]=(small[h]%p*steps[-1][1])%p
            small[h+1:]-=(small[h+1:,l:l+1]%p)*small[h]
            piv.append(j+l)
            h+=1
            if h==m-r: break
        if not h:continue
        # Reconstruct reduced pivot rows by their h x h coordinate inverse.
        Q=M[r+perm[:h],j:].copy()
        labels=[l for l,v in steps]
        T=Q[:,labels].copy()
        I=np.eye(h)
        for s,(l,v) in enumerate(steps):
            assert T[s,s]%p*v%p==1
            I[s]=(I[s]%p*v)%p
            T[s]=(T[s]%p*v)%p
            z=(T[:,s:s+1]%p); z[s]=0
            I-=z*I[s]
            T-=z*T[s]
        Q=(I%p@Q)%p
        changed=np.nonzero(perm!=np.arange(m-r))[0]
        M[r+changed,j:]=M[r+perm[changed],j:]
        M[:,j:] -= M[:,[j+l for l in labels]] @ Q
        # Keep all prior inactive coordinates zero on current pivot rows, free entries are already determined.
        M[:,j:] -= np.floor(M[:,j:]/p)*p
        M[r:r+h,j:]=Q
        r+=h
    if not ker:return len(piv)
    free=np.setdiff1d(np.arange(n),np.array(piv,dtype=int))
    B=np.zeros((n,len(free)))
    B[free]=np.eye(len(free)); B[piv]=(-M[:r,free])%p
    K=M[r:,n:].copy()
    assert not np.any((A@B)%p) and not np.any((K@A)%p)
    return K,B
def one(a,b,c,r,seed=1):
    L=a+b-2
    rng=np.random.Generator(np.random.PCG64(seed))
    def rand(m,n):return rng.integers(0,p,(m,n),dtype=np.int64).astype(np.float64)
    X=rand(r,a);Y=rand(r,b);Z=rand(r,c)
    X[:,0]=Y[:,0]=1
    rad=(X[:,:,None]*Y[:,None,:]).reshape(r,a*b)%p
    _,W=reduce(rad)
    if W.shape[1]!=a*b-r:return -1,0,0
    E=W.shape[1]
    W=W.reshape(a,b,E)
    R0=Y@W.transpose(1,0,2)[:,1:,:].reshape(b,-1)
    R1=X@W[:,1:,:].reshape(a,-1)
    M=np.hstack((R0,R1)).reshape(r,L,E)%p
    K=[];B=[];groups=np.array_split(np.arange(r),c)
    for g in groups:
        lft,rgt=reduce(M[g].reshape(-1,E))
        K.append(lft); B.append(rgt)
    ds=sum(T.shape[1] for T in B)
    hh=sum(T.shape[0] for T in K)
    assert hh-ds==r*L-c*E
    assert max(hh,ds)<=20000
    # For each label precompute K_{i,label} M_label.
    out=[]
    for i,g in enumerate(groups):
        C=np.stack([K[i][:,l*L:(l+1)*L]@M[u] for l,u in enumerate(g)])%p
        H=K[i].shape[0]
        blocks=[]
        for j,F in enumerate(B):
            if not F.shape[1]:continue
            if i==j:blocks.append(np.zeros((H,F.shape[1])));continue
            Mij=(Z[g,j]@C.reshape(len(g),-1)).reshape(H,E)%p
            blocks.append(Mij@F)
        out.append(np.hstack(blocks)%p)
    return ds,hh,reduce(np.vstack(out),False)

import multiprocessing as mp
def run(case):
    for seed in (1,2,3,4,5):
        dim,rows,rank=one(*case,seed=seed)
        if dim>0 and rank==dim:break
    return [*case,dim,rows,rank,seed]
def batch(cases,workers=4):
    with mp.Pool(workers) as pool:
        for ans in pool.imap_unordered(run,sorted(cases,key=lambda x:-x[0]*x[1]*x[2])):
            print(*ans,flush=True)
            assert ans[4]>0 and ans[4]==ans[6]

if __name__=="__main__":
    batch(json.load(sys.stdin),int(sys.argv[1]) if len(sys.argv)>1 else 4)
