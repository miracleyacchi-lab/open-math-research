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

from math import gcd
P=1009
def kernel(A, bs=24):
    A=np.ascontiguousarray(np.asarray(A,dtype=np.int64)%P,dtype=np.float64)
    nr,nc=A.shape
    assert max(nr,nc)*(P-1)**2 < 2**53
    rank=0; piv=[]
    for lo in range(0,nc,bs):
        if rank==nr: break
        hi=min(nc,lo+bs); r0=rank
        M=np.zeros((nr-r0,hi-lo),dtype=np.float64)
        for j in range(lo,hi):
            I=np.flatnonzero(A[rank:,j])
            if not len(I): continue
            i=int(I[0]+rank); k=rank-r0
            if i!=rank:
                A[[i,rank]]=A[[rank,i]]
                M[[i-r0,k]]=M[[k,i-r0]]
            v=pow(int(A[rank,j]),-1,P)
            if hi<nc:
                row=A[rank,hi:].astype(np.int64)
                if k: row-=(M[k,:k]@A[r0:rank,hi:]).astype(np.int64)
                A[rank,hi:]=((row%P)*v)%P
            A[rank,j:hi]=(A[rank,j:hi].astype(np.int64)*v)%P
            if rank+1<nr:
                inp=A[rank+1:,j].copy()
                M[k+1:,k]=inp
                A[rank+1:,j:hi]=(A[rank+1:,j:hi]-inp[:,None]*A[rank,j:hi]).astype(np.int64)%P
            piv.append(j); rank+=1
            if rank==nr: break
        k=rank-r0
        if k and rank<nr and hi<nc:
            A[rank:,hi:]=(A[rank:,hi:]-M[k:,:k]@A[r0:rank,hi:]).astype(np.int64)%P
    free=[j for j in range(nc) if j not in set(piv)]
    X=np.zeros((nc,len(free)),dtype=np.float64)
    X[free]=np.eye(len(free))
    if free:
        for i in range(rank-1,-1,-1):
            p=piv[i]
            X[p]=(-(A[i,p+1:]@X[p+1:]).astype(np.int64))%P
    return X.astype(np.int64)





def one_block(a,b,c,r,seed=1,sparse=True,forced=0):
    L=a+b-2; E=a*b-r; n=r//c; hi=r-n*c; lo=c-hi
    batches=gcd(lo,hi) if lo and hi else max(lo,hi)
    if forced:
        assert batches%forced==0
        batches=forced
    hh0,ll0=hi//batches,lo//batches
    sizes=[n+1]*hh0+[n]*ll0
    k=sum(sizes)
    rng=np.random.Generator(np.random.PCG64(seed))
    def rand(m,n):return rng.integers(0,p,(m,n),dtype=np.int64).astype(np.float64)
    X=rand(k,a);Y=rand(k,b);Z=rand(k,len(sizes))
    X[:,0]=Y[:,0]=1

    if sparse and k<r:

        counts=np.full(a,(r-k)//a,dtype=np.int64)
        counts[:(r-k)%a]+=1
        rng.shuffle(counts)
        ext=[]; cols=[]
        for j,t in enumerate(counts):
            _,F=reduce(rand(int(t),b))
            if F.shape[1]!=b-t:print('row',j,t,F.shape);return (-1,0,0,batches)
            ext.append(F)
            cols.append((Y@F*X[:,j:j+1])%p)
        A=np.hstack(cols)
        _,W0=reduce(A)
        if W0.shape[1]!=E:print('W0',W0.shape,E);return (-1,0,0,batches)
        W=np.zeros((a,b,E))
        left=0
        for j,F in enumerate(ext):
            rgt=left+F.shape[1]
            W[j,:,:]=(F@W0[left:rgt])%p
            left=rgt
        W=W.reshape(a*b,E)
    else:
        XX=rand(r-k,a); YY=rand(r-k,b); XX[:,0]=YY[:,0]=1
        A=np.vstack([(X[:,:,None]*Y[:,None,:]).reshape(k,a*b),(XX[:,:,None]*YY[:,None,:]).reshape(r-k,a*b)])%p
        W=kernel(A).astype(np.float64)
        if W.shape[1]!=E:return (-1,0,0,batches)
    del A

    W=W.reshape(a,b,E)
    WF=np.ascontiguousarray(W.transpose(1,0,2)[:,1:,:].reshape(b,-1))
    WS=np.ascontiguousarray(W[:,1:,:].reshape(a,-1))
    del W
    def jmat(g):
        R0=Y[g]@WF
        R1=X[g]@WS
        return np.hstack((R0,R1)).reshape(len(g),L,E)%p
    K=[];B=[];groups=np.split(np.arange(k),np.cumsum(sizes)[:-1])
    for g in groups:
        lft,rgt=reduce(jmat(g).reshape(-1,E))
        expected=min(E,len(g)*(L-len(g)+1))
        if rgt.shape!=(E,E-expected) or lft.shape!=(len(g)*L-expected,len(g)*L): print('GROUP',len(g),E,expected,rgt.shape,lft.shape,flush=True);return (-1,0,0,batches)
        K.append(lft);B.append(rgt)
    ds=sum(T.shape[1] for T in B); hh=sum(T.shape[0] for T in K)
    assert (hh-ds)*batches==r*L-c*E and max(hh,ds)<=20000
    if not ds:return ds,hh,0,batches
    out=[]
    for i,g in enumerate(groups):
        M=jmat(g)
        C=np.stack([K[i][:,l*L:(l+1)*L]@M[l] for l in range(len(g))])%p
        H=K[i].shape[0]; bl=[]
        for j,F in enumerate(B):
            if not F.shape[1]:continue
            if i==j:bl.append(np.zeros((H,F.shape[1])));continue
            Mij=(Z[g,j]@C.reshape(len(g),-1)).reshape(H,E)%p
            bl.append(Mij@F)
        out.append(np.hstack(bl)%p)
    return ds,hh,reduce(np.vstack(out),False),batches

def solve(c):
    a,b,C,r=c
    n=r//C;hi=r-n*C;d=gcd(C-hi,hi)
    for forced in (j for j in range(d,0,-1) if d%j==0):
        for sparse in (True,False):
            N,H,Q,g=one_block(*c,sparse=sparse,forced=forced)
            if N>=0 and Q==N: return [*c,N,H,Q,g,1,sparse]
    return [*c,N,H,Q,g,1,sparse]

MANIFEST = [[13,43,49,266,172,173,172,7,1,False],[13,44,52,278,663,664,663,2,1,False],[13,55,64,352,106,106,106,16,1,False],[13,93,94,574,1722,1725,1722,2,1,False],[13,103,105,642,1333,1334,1333,3,1,True],[13,124,125,775,228,228,228,25,1,True],[13,129,133,817,300,300,300,19,1,True],[13,189,190,1197,630,630,630,19,1,True],[13,220,224,1408,480,480,480,32,1,True],[13,225,232,1450,267,267,267,58,1,True],[13,247,249,1577,232,232,232,83,1,True],[13,304,309,1957,270,270,270,103,1,True],[13,357,360,2295,840,840,840,45,1,True],[13,361,369,2337,308,308,308,123,1,True],[13,384,385,2464,564,564,564,77,1,True],[13,544,550,3520,756,756,756,110,1,True],[13,675,679,4365,1296,1296,1296,97,1,True],[13,754,756,4872,1850,1850,1850,84,1,True]]
if __name__=="__main__":
    for a,b,c,r,cols,rows,rank,d,seed,sparse in MANIFEST:
        ans=one_block(a,b,c,r,seed=seed,sparse=sparse,forced=d)
        assert ans==(cols,rows,rank,d), (a,b,c,r,ans)
        print(a,b,c,r,*ans,seed,sparse,flush=True)
