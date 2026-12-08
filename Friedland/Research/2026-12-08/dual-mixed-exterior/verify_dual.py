import sys
from pathlib import Path
import numpy as np
from itertools import combinations, product
here=Path(__file__).resolve().parent
if (here/'base_verify.py').exists():
    from base_verify import null, rank, rref
else:
    sys.path.insert(0,str(here.parent/'multigraded-mixed-detector'))
    from verify import null, rank, rref

def build(p,seed,jumps):
    rng=np.random.default_rng(seed); a,m,r=11,12,48; gs=[3,3,3,2]; ts=[13,13,13,8]
    Y=rng.integers(0,p,(r,m),dtype=np.int64); Z=rng.integers(0,p,(r,m),dtype=np.int64)
    N=null((Y[:,:,None]*Z[:,None,:]).reshape(r,m*m)%p,p); H=N.shape[1]; assert H==96
    NN=N.reshape(m,m,H); yy=np.einsum('ij,jkh->ikh',Y,NN)%p; zz=np.einsum('ij,kjh->ikh',Z,NN)%p
    B=np.concatenate([zz[-1],yy[-1]],axis=0); _,idx=rref(B.T,p); B=B[idx]; assert len(idx)==22
    ds=[]; ns=[]; Ps=[]; off=0
    for gi,(d,t) in enumerate(zip(gs,ts)):
        X=rng.integers(0,p,(t,d),dtype=np.int64)
        if gi<jumps:
            X[1]=X[0]
            assert np.any(X[0]) and rank(Y[off:off+2],p)==rank(Z[off:off+2],p)==2
        C=np.vstack([(X[j,:,None,None]*v[None,:,:]).transpose(1,0,2).reshape(m,d*H) for j in range(t) for v in [zz[off+j],yy[off+j]]])%p
        K=null(C,p); n=K.shape[1]; expected=d*H-t*(2*m-2); ds.append(expected); ns.append(n)
        A=K.reshape(d,H,n); Ps.append([(B@A[i])%p for i in range(d)]); off+=t
    assert ds==[2,2,2,16] and ns==[d+2*(i<jumps) for i,d in enumerate(ds)]
    return ds,ns,Ps

def det(M,p):
    A=np.array(M,dtype=np.int64)%p; ans=1
    for j in range(len(A)):
        ix=np.flatnonzero(A[j:,j])
        if not len(ix):return 0
        k=j+int(ix[0])
        if k!=j:A[[j,k]]=A[[k,j]];ans=-ans
        x=int(A[j,j]);ans=ans*x%p;A[j,j:]=A[j,j:]*pow(x,-1,p)%p
        A[j+1:,j:]=(A[j+1:,j:]-A[j+1:,j,None]*A[j,None,j:])%p
    return ans%p

def wedge2(M,p):
    rows=list(combinations(range(M.shape[0]),2));cols=list(combinations(range(M.shape[1]),2))
    return np.array([[int(M[i,a])*int(M[j,b])-int(M[i,b])*int(M[j,a]) for a,b in cols] for i,j in rows],dtype=np.int64)%p

def parity(seq):return (-1)**sum(i>j for a,i in enumerate(seq) for j in seq[a+1:])

def run(p,G,seed=20261208):
    ds,ns,Ps=build(p,seed,G)
    if G==0:
        assert rank(np.concatenate([sum(P)%p for P in Ps],axis=1),p)==22
        print(p,'ordinary quotas',ds,'joint 22/22',flush=True);return
    rng=np.random.default_rng(seed+999)
    O=np.concatenate([sum(int(x)*P for x,P in zip(rng.integers(0,p,len(PG)),PG))%p for PG in Ps[G:]],axis=1)
    assert rank(O,p)==O.shape[1];Q=null(O.T,p).T;assert len(Q)==2*G
    pts=list(np.eye(3,dtype=np.int64));pts += [pts[i]+pts[j] for i,j in combinations(range(3),2)]
    W=[]
    for g in range(G):
        basis=[Q@P%p for P in Ps[g]]
        W.append(np.array([wedge2(sum(int(x)*P for x,P in zip(X,basis))%p,p).T for X in pts]))
    target=list(combinations(range(2*G),2));idx={I:i for i,I in enumerate(target)}
    if G==1:E=W[0][:,:,0]
    elif G==2:
        A=np.zeros((len(target),len(target)),dtype=np.int64)
        for I in target:
            J=tuple(i for i in range(4) if i not in I);A[idx[I],idx[J]]=parity(I+J)
        E=np.einsum('axi,ij,byj->abxy',W[0],A,W[1],optimize=True).reshape(36,36)%p
    elif G==3:
        A=np.zeros((len(target),)*3,dtype=np.int64)
        for I,J in product(target,repeat=2):
            if set(I)&set(J):continue
            K=tuple(i for i in range(6) if i not in I+J);A[idx[I],idx[J],idx[K]]=parity(I+J+K)
        E=np.einsum('axi,byj,ijk,czk->abcxyz',W[0],W[1],A,W[2],optimize=True).reshape(216,216)%p
    else:raise AssertionError
    assert rank(E,p)==6**G
    pairs=list(combinations(range(4),2));idxs=list(product(range(6),repeat=G))
    for j in range(10):
        ii,jj=rng.integers(0,len(E),2);cols=[]
        for g,ai,bi in zip(range(G),idxs[ii],idxs[jj]):
            M=Q@sum(int(x)*P for x,P in zip(pts[ai],Ps[g]))%p;cols.append(M[:,pairs[bi]])
        assert det(np.concatenate(cols,axis=1),p)==E[ii,jj]
    print(p,'jumps',G,'special',ns,'source',sum(ns),'target',22,'detector',E.shape,'rank',6**G,'direct entries 10/10',flush=True)

if __name__=='__main__':
    for p in [1009,1013]:
        for G in range(4):run(p,G)
