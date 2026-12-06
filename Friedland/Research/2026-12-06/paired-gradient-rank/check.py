"""Exact tests for paired gradient rank and invariant partition formula.
Run from repository: imports previous proof's elimination and pencil code.
"""
from collections import Counter
from itertools import combinations, product
from functools import lru_cache
from pathlib import Path
import sys
import numpy as np
# In the research repository, the two directories are siblings.
prev=Path(__file__).resolve().parent.parent/'tight-gradient-blocks'
if not prev.exists():
    prev=Path('/mnt/data/friedland-tight-blocks')
sys.path.insert(0,str(prev))
from verify import rank,null,pencils,paired_pred,actual_gradients,choose_cases

def sublists(I):
    for k in range(len(I)+1):
        yield from combinations(I,k)

def rcut(L,I,p):
    return rank(L[list(I)].reshape(-1,L.shape[-1]),p) if I else 0

def formula(L,N,p):
    O=tuple(range(N));B0=tuple(range(N,len(L)))
    return min([len(L)]+[rcut(L,O+J,p)-1+len(B0)-len(J) for J in sublists(B0)])

def line_rank(L,p,rng):
    x=rng.integers(0,p,L.shape[-1]);s=L@x%p
    if np.any(np.all(s==0,axis=1)):return -1
    rows=(s[:,1,None]*L[:,0]-s[:,0,None]*L[:,1])%p
    return rank(rows,p)

def partition_rank(L,p):
    m=len(L)
    @lru_cache(None)
    def g(mask):
        return rcut(L,[i for i in range(m) if mask>>i&1],p)-1
    @lru_cache(None)
    def opt(mask):
        if not mask:return 0
        bit=mask&-mask;rest=mask^bit;sub=rest;best=m
        while True:
            t=bit|sub;best=min(best,g(t)+opt(mask^t))
            if not sub:break
            sub=(sub-1)&rest
        return best
    return opt((1<<m)-1)

def abstract(p,rng):
    C=Counter()
    for N in (2,4,6,8):
        for b in (1,2):
            for R in range(4,2*N+1):
                for ext in product(range(3),repeat=b):
                    S=R+sum(ext);L=np.zeros((N+b,2,S),np.int64)
                    # Vandermonde: all vectors in first R coords full spark.
                    t=1;z=R
                    for h in range(N+b):
                        for j in range(2):
                            if h>=N and j<ext[h-N]:
                                L[h,j,z]=1;z+=1
                            else:
                                L[h,j,:R]=[pow(t,k,p) for k in range(R)];t+=1
                    assert all(rcut(L,[i,i+1],p)==4 for i in range(0,N,2))
                    assert rcut(L,list(range(N,N+b)),p)>=b+1
                    a=formula(L,N,p);e=partition_rank(L,p)
                    assert a==e,(N,b,R,ext,a,e)
                    lr=max(line_rank(L,p,rng) for _ in range(3))
                    assert lr==a,(N,b,R,ext,lr,a)
                    C['configurations']+=1;C['deficient']+=a<N+b
    print('abstract',p,dict(C),flush=True)

def common_zero_probes(P,Q,p,rng,k,base):
    U,V=P.shape
    W=[np.outer(np.eye(U,dtype=np.int64)[i],np.eye(V,dtype=np.int64)[j]).ravel() for i in range(base) for j in range(base)]
    b=np.eye(U,dtype=np.int64)[base];c=np.eye(V,dtype=np.int64)[base]
    W.append(np.outer(b,c).ravel());probes=[(b,c)]
    assert np.all(np.array(W)@np.array([P.ravel(),Q.ravel()]).T%p==0)
    for _ in range(30*(k+1)):
        if len(probes)==k:return probes,np.array(W)
        x=rng.integers(0,p,U);Z=null(np.array([x@P%p,x@Q%p]),p)
        y=rng.integers(0,p,len(Z))@Z%p
        w=np.outer(x,y).ravel()%p
        if rank(np.array(W+[w]),p)>len(W):
            W.append(w);probes.append((x,y))
    raise RuntimeError('probe construction did not complete')

def one_row(B,C,h,k,p):
    q,n,U=B.shape;V=C.shape[-1]
    cols=[np.outer(B[j,i]-B[j,h],C[j,i]-C[j,h]).ravel() for j in range(q) for i in range(n) if i!=h]
    cols += [np.outer(B[j,k]-B[j,h],C[l,k]-C[l,h]).ravel() for j in range(q) for l in range(q) if j!=l]
    L=null(np.array(cols),p).reshape(-1,U,V)
    return L

def grad(B,C,F,h,j0,i,p):
    q,n,U=B.shape;V=C.shape[-1]
    y=B[j0,i]-B[j0,h];z=C[j0,i]-C[j0,h]
    e=F@z%p;f=y@F%p
    ids=[j for j in range(q) if j!=j0]
    return np.hstack([(-e@B[ids,h].T)%p,e,(-f@C[ids,h].T)%p,f])

def pair_witness(p,rng,cases):
    cnt=Counter()
    for q,u,v,n in cases:
        U=u-q;V=v-q;assert U>=q+1 and V>=q+2
        assert U*V==q*q+q*(n-2)+2
        P=np.zeros((U,V),np.int64);Q=P.copy()
        P[q,0]=P[1,q]=1;Q[q,1]=Q[1,q+1]=1
        # Row b and row e_2 give four independent evaluations.
        assert rank(np.array([P[q],Q[q],P[1],Q[1]]),p)==4
        probes,W=common_zero_probes(P,Q,p,rng,q*(n-2),q)
        assert len(W)==U*V-2 and rank(W,p)==U*V-2
        B=np.zeros((q,n,U),np.int64);C=np.zeros((q,n,V),np.int64);h=2;k=3
        B[:,k,:q]=np.eye(q,dtype=np.int64);C[:,k,:q]=np.eye(q,dtype=np.int64)
        F=np.array([P,Q]);b,c=probes[0]
        def lim(h):
            e=F@c%p;f=b@F%p
            return np.hstack([(-e@B[1:,h].T)%p,e,(-f@C[1:,h].T)%p,f])
        assert rank(np.vstack([lim(h),lim(k)]),p)==4
        idx=0
        for i in range(n):
            if i in (h,k):continue
            for j in range(q):
                x,y=probes[idx];idx+=1;B[j,i]=x;C[j,i]=y
        assert idx==len(probes)
        achieved=False
        for a in (7,11,19):
            Bb=B.copy();Cc=C.copy();ids=[i for i in range(n) if i not in (h,k)]
            Bb[:,ids]=Bb[:,ids]*a%p;Cc[:,ids]=Cc[:,ids]*a%p
            Fh=one_row(Bb,Cc,h,k,p);Fk=one_row(Bb,Cc,k,h,p)
            cnt['finite_trials']+=1
            if len(Fh)!=2 or len(Fk)!=2:continue
            g0=grad(Bb,Cc,Fh,h,0,0,p);g1=grad(Bb,Cc,Fk,k,0,0,p)
            if rank(np.vstack([g0,g1]),p)==4:achieved=True;break
        assert achieved,(p,q,u,v,n)
        cnt['witnesses']+=1;cnt['probe_basis_size']+=len(W)
    print('pair witnesses',p,dict(cnt),flush=True)

def centered_group_witness(p,rng,cases):
    cnt=Counter()
    for q,u,v,n in cases:
        U,V=u-q,v-q;P=np.zeros((U,V),np.int64);Q=P.copy()
        # Anchor h is zero. Its predecessor product is the first q-by-q block.
        P[q,0]=P[1,q]=1
        Q[q,1]=Q[q,q+1]=1;Q[1,q+1]=-1
        eu=np.eye(U,dtype=np.int64);ev=np.eye(V,dtype=np.int64)
        b,c=eu[q],ev[q];bp,cp=b+eu[1],ev[q+1]
        assert rank(np.array([P[q],Q[q],P[1],Q[1]]),p)==4
        W=[np.outer(eu[j],ev[k]).ravel() for j in range(q) for k in range(q)]
        probes=[(b,c),(bp,cp)];W+= [np.outer(x,y).ravel() for x,y in probes]
        assert rank(np.array(W),p)==len(W)
        assert not np.any(np.array(W)@np.array([P.ravel(),Q.ravel()]).T%p)
        for _ in range(30*(q*(n-2)+1)):
            if len(probes)==q*(n-2):break
            x=rng.integers(0,p,U);Z=null(np.array([x@P%p,x@Q%p]),p)
            y=rng.integers(0,p,len(Z))@Z%p;w=np.outer(x,y).ravel()%p
            if rank(np.array(W+[w]),p)>len(W):W.append(w);probes.append((x,y))
        assert len(W)==U*V-2
        h,k=2,3;B=np.zeros((q,n,U),np.int64);C=np.zeros((q,n,V),np.int64)
        B[:,k,:q]=np.eye(q,dtype=np.int64);C[:,k,:q]=np.eye(q,dtype=np.int64)
        i=0
        for row in range(n):
            if row in (h,k):continue
            for j in range(q):
                B[j,row],C[j,row]=probes[i];i+=1
        # Center group coordinates at base row 0, preserving all differences.
        B=(B-B[:,0:1])%p;C=(C-C[:,0:1])%p
        F=one_row(B,C,h,k,p);assert len(F)==2
        G=grad(B,C,F,h,0,0,p)
        I=[0,q-1+U] # alpha_2 and beta_2 in the centered chart
        assert rank(G[:,I],p)==2
        cnt['witnesses']+=1;cnt['probe_basis_size']+=len(W)
    print('centered group witnesses',p,dict(cnt),flush=True)

def actual(p,rng,cases):
    cnt=Counter()
    for q,u,v,n in cases:
        pred,ell=paired_pred(n);B=rng.integers(0,p,(q,n,u-q));C=rng.integers(0,p,(q,n,v-q));L=pencils(B,C,p,pred)
        assert L is not None
        N=n-ell
        for j0 in (0,q-1):
            g,Q=actual_gradients(B,C,L,j0,p);g=np.concatenate([g[ell-1:],g[:ell-1]],axis=0)
            assert all(rcut(g,[i,i+1],p)==4 for i in range(0,N,2))
            assert rcut(g,list(range(N,len(g))),p)==2*(ell-1)
            if ell==3:cnt['special_pair_rank4']+=1
            # Centered coordinate derivatives are cross evaluations at other group base factors.
            Bc=(B-B[:,0:1])%p;Cc=(C-C[:,0:1])%p
            ids=[j for j in range(q) if j!=j0]
            for h in range(1,n):
                F=one_row(Bc,Cc,h,pred[h],p);assert len(F)==2
                G=grad(Bc,Cc,F,h,j0,0,p)
                if pred[h]==0:
                    assert not np.any(G[:,list(range(q-1))+list(range(q-1+(u-q),2*(q-1)+(u-q)))])
                    cnt['predecessor_group_zero']+=1
                else:
                    assert rank(G[:,[0,q-1+(u-q)]],p)==2
                    cnt['centered_group_rank2']+=1
            a=formula(g,N,p)
            lr=max(line_rank(g,p,rng) for _ in range(2))
            assert lr==a
            if len(g)<=10:assert partition_rank(g,p)==a;cnt['exhaustive_partitions']+=1
            cnt['base_points']+=1;cnt['paired_rank4']+=N//2;cnt['full_line_rank']+=a==n-1
    print('actual',p,dict(cnt),flush=True)

if __name__=='__main__':
    cases=choose_cases()[:8]
    print('actual cases',cases,flush=True)
    for p in (1009,1013):
        rng=np.random.default_rng(2026120621+p)
        abstract(p,rng);pair_witness(p,rng,cases);centered_group_witness(p,rng,cases);actual(p,rng,cases)
