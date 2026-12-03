import numpy as np
from explore import blocks,rank

def rr(M,p):
    M=np.asarray(M,dtype=np.int64).copy()%p; k=0; piv=[]
    for j in range(M.shape[1]):
        a=np.flatnonzero(M[k:,j])
        if not len(a):continue
        i=k+a[0]; M[[i,k]]=M[[k,i]]; M[k]=M[k]*pow(int(M[k,j]),-1,p)%p
        ids=np.flatnonzero(M[:,j]); ids=ids[ids!=k]; M[ids]=(M[ids]-M[ids,j,None]*M[k])%p
        piv.append(j);k+=1
        if k==M.shape[0]:break
    return M,piv

def kernel(M,p):
    R,P=rr(M,p); F=[i for i in range(M.shape[1]) if i not in P]; K=np.zeros((M.shape[1],len(F)),dtype=np.int64);K[F,np.arange(len(F))]=1
    if P:K[P,:]=-R[:len(P),F]%p
    return K

def incidence(A,B,C,r):
    a,b,c=map(len,(A,B,C)); E=blocks(A,B,C,r); M=[]; I=[]
    for edges in E:
        ids=np.array([(i,a+j,a+b+k) for i,j,k in edges],dtype=int).reshape(-1,3); I.append(ids)
        mat=np.zeros((a+b+c,len(edges)),dtype=np.int64)
        mat[ids.ravel(),np.repeat(np.arange(len(edges)),3)]=1;M.append(mat)
    return M,I

def first_order(A,B,C,r,p=1009,seed=123):
    M,I=incidence(A,B,C,r); K=[kernel(m,p) for m in M]; L=[kernel(m.T,p) for m in M]; delta=sum(x.shape[1] for x in K); off=np.cumsum([0]+[x.shape[1] for x in K]); rows=np.cumsum([0]+[x.shape[1] for x in L]);D=M[0].shape[0];rng=np.random.default_rng(seed); W=rng.integers(0,p,(r,D),dtype=np.int64);P=np.zeros((rows[-1],delta),dtype=np.int64)
    for t in range(r):
        if not K[t].shape[1]:continue
        for u in range(r):
            if not L[u].shape[1]:continue
            w=W[(u-t)%r,I[t]]; F=M[t]*w.sum(axis=1)[None,:]
            P[rows[u]:rows[u+1],off[t]:off[t+1]]=(L[u].T@F@K[t])%p
    return delta,rank(P,p),W

if __name__=='__main__':
 from explore import beatty
 import math
 for a,b,c in [(3,3,3),(3,5,5),(4,4,4),(5,5,5),(5,6,7),(6,6,6),(7,7,7),(7,8,9),(8,8,8),(5,15,35),(6,18,49),(7,15,22),(8,30,44)]:
    r=(a*b*c+a+b+c-3)//(a+b+c-2);A=list(range(a));B=[j*a%r for j in range(b)];C=beatty(c,r)
    if len(set(B))<b:B=list(np.random.default_rng(129).choice(r,b,replace=False))
    d,k,_=first_order(A,B,C,r);print((a,b,c,r),d,k,d-k,flush=True)
