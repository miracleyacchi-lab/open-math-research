#!/usr/bin/env python3
"""Exact modular replay of adapted-factor border elimination.
Same coefficients, core basis and stacking tests as the retained profiles.
Only the local elimination order and representation change.
"""
import numpy as np
from pathlib import Path
from bisect import bisect_right,bisect_left
from time import perf_counter
import json
P=1009
class LCG:
    def __init__(self,seed): self.seed=seed
    def draw(self,n):
        out=[]
        for _ in range(n):
            self.seed=(1664525*self.seed+1013904223)&0xffffffff
            out.append((self.seed>>8)%P)
        return np.array(out,dtype=np.int64)
def elim(A,n,full=False):
    A=np.asarray(A,dtype=np.int64).copy();r=0;ps=[]
    for j in range(n):
        if r==len(A):break
        ks=np.flatnonzero(A[r:,j])
        if not len(ks):continue
        k=r+int(ks[0]);A[[r,k]]=A[[k,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,P)%P
        ids=np.arange(len(A)) if full else np.arange(r+1,len(A));ids=ids[(ids!=r)&(A[ids,j]!=0)]
        A[ids,j:]=(A[ids,j:]-A[ids,j,None]*A[r,j:])%P
        ps.append(j);r+=1
    return r,A,ps
def nullbasis(A,n):
    r,R,ps=elim(A,n,True);free=[j for j in range(n) if j not in ps]
    K=np.zeros((n,len(free)),np.int64);K[free,np.arange(len(free))]=1
    if ps:K[ps,:]=-R[:r,free]%P
    assert not np.any(A@K%P)
    return K

def project(y,w):
    """Quotient coordinates by the actual y direction, core basis unchanged."""
    i=0 if y[0] else 1
    assert y[i]!=0
    t=int(w[i])*pow(int(y[i]),-1,P)%P
    c=(w-t*y)%P
    assert c[i]==0
    return np.concatenate([c[1-i:2-i],c[2:]])

def build(c):
    a,m,h,q,k,d,N,seed,p=[c[x] for x in ("a","m","h","q","k","d","N","seed","templates")]
    coordinate=c["kind"]=="torus"
    H=h+2;b=2*h+1;B=a*4*(h+1)
    assert a*q+k==(a*m*m+a+2*m-3)//(a+2*m-2)
    gen=LCG(seed)
    if coordinate:Y=Z=np.eye(h,dtype=np.int64)[:k]
    else:Y=gen.draw(k*h).reshape(k,h);Z=gen.draw(k*h).reshape(k,h)
    K=[];active=[]
    for i in range(a):
        rows=[np.outer(Y[t],Z[t]).ravel()%P for t in range(k)]
        if i<k:
            for j in range(h):
                w=np.zeros((h,h),np.int64);w[j,:]=Z[i];rows.append(w.ravel())
            for j in range(h):
                w=np.zeros((h,h),np.int64);w[:,j]=Y[i];rows.append(w.ravel())
        Ki=nullbasis(np.array(rows,np.int64).reshape(-1,h*h),h*h)
        assert Ki.shape[1]==h*h-k-(2*(h-1) if i<k else 0)
        if coordinate:
            for j in range(Ki.shape[1]):
                nz=np.flatnonzero(Ki[:,j]);assert len(nz)==1 and Ki[nz[0],j]==1
                active.append((i,int(nz[0])//h,int(nz[0])%h))
        K.append(Ki)
    off=np.cumsum([0]+[x.shape[1] for x in K]).tolist();assert off[-1]==N
    ix=[(i,j) for i in range(h+1) for j in range(h+1) if i==0 or j==0]+[(i,j) for i in range(1,h+1) for j in range(1,h+1)]
    ii,jj=np.array(ix).T;assert len(ix)==(h+1)**2
    pool=[];coupling=0
    E=np.eye(H,dtype=np.int64)
    mixc=np.repeat(np.arange(k),4)
    for _ in range(p):
        f=gen.draw(a*(a+2*H)).reshape(a,a+2*H)
        X,y,z=f[:,:a],f[:,a:a+H],f[:,a+H:]
        rx,XX,_=elim(np.concatenate([X,np.eye(a,dtype=np.int64)],axis=1),a,True)
        assert rx==a,('X',a,m)
        Xi=XX[:,a:];assert np.array_equal(Xi@X%P,np.eye(a,dtype=np.int64))
        pure=[];parts=[];core=np.zeros((4*k,N),np.int64);D=0
        for i in range(a):
            Yp=np.array([project(y[i],w) for w in y]);Zp=np.array([project(z[i],w) for w in z]);assert not np.any(Yp[i]) and not np.any(Zp[i])
            T=(Yp[:,ii]*Zp[:,jj]%P)[np.arange(a)!=i]
            rr,R,ps=elim(T,b,True);fr=[j for j in range(b) if j not in ps]
            assert rr==min(b,a-1),(a,m,'local',i,rr)
            assert not np.any(R[rr:,:b]);D+=len(fr)
            M=np.concatenate([X[i,j]*K[j] for j in range(a)],axis=1)%P
            pure.append(R[rr:,b:]@M%P)
            V=[]
            for t in range(k):
                ym=np.r_[0,Y[t]];zm=np.r_[0,Z[t]]
                for l in range(2):V.append(project(y[i],E[l])[ii]*zm[jj])
                for l in range(2):V.append(ym[ii]*project(z[i],E[l])[jj])
            V=np.array(V,np.int64).reshape(4*k,(h+1)**2)*Xi[mixc,i,None]%P
            V=(V-V[:,ps]@R[:rr])%P
            assert not np.any(V[:,ps])
            parts.append(V[:,fr]);core=(core+V[:,b:]@M)%P
        coupling=max(coupling,D);assert D==a*max(0,2*h+2-a)
        M=np.concatenate(parts+[core],axis=1)
        rm,RM,_=elim(M,D,True);assert rm==D,(a,m,'mix',rm,D)
        assert not np.any(RM[rm:,:D]);res=np.concatenate(pure+[RM[rm:,D:]],axis=0)%P
        assert res.shape==(d,N),(a,m,res.shape,d,N)
        assert elim(res,N)[0]==d,(a,m,'res')
        pool.append(res)
    return off,pool,active,dict(a=a,m=m,templates=p,slice_checks=a*p,old_border=B,local_border=b,local_width=(h+1)**2,free_coupling=coupling)

def window_check(off,pool,d):
    N=off[-1];W=[(off[bisect_right(off,j)-1],off[bisect_left(off,min(N,j+d))]) for j in range(0,N,d)]
    pending=np.zeros((0,0),np.int64);prev=0;departed=0
    for n,(l,r) in enumerate(W):
        old=np.zeros((len(pending),r-l),np.int64);old[:,:prev-l]=pending
        M=np.concatenate([old,pool[n%len(pool)][:,l:r]],axis=0)
        end=W[n+1][0] if n+1<len(W) else N
        s=end-l;rk,R,_=elim(M,s);assert rk==s,('window',n,rk,s)
        rem=R[rk:,s:];pr,RR,_=elim(rem,r-end);pending=RR[:pr];prev=r;departed+=s
    assert departed==N;return len(W)

def run(c):
    a,m,h,q,k,d,N=[c[x] for x in ("a","m","h","q","k","d","N")]
    off,pool,active,r=build(c)
    if c["kind"]=="window":
        r["checks"]=window_check(off,pool,d)
    elif c["kind"]=="packet":
        groups=c["groups"]
        assert sorted(i for g in groups for i in g["slices"])==list(range(a))
        assert sum(g["templates"] for g in groups)<=q
        for g in groups:
            cols=[j for i in g["slices"] for j in range(off[i],off[i+1])]
            assert elim(np.concatenate(pool[:g["templates"]],axis=0)[:,cols],len(cols))[0]==len(cols)
        r["checks"]=len(groups)
        r["window_checks"]=window_check(off,pool[:c["window_templates"]],d)
    else:
        w=c["weights"] or [h*h*i for i in range(a)]+[h*j for j in range(h)]+list(range(h))
        weights=[w[i]+w[a+j]+w[a+h+l] for i,j,l in active]
        assert len(set(weights))==N
        order=sorted(range(N),key=weights.__getitem__)
        for t in range(0,N,d):
            cols=order[t:t+d];assert elim(pool[0][:,cols],len(cols))[0]==len(cols)
        r["checks"]=(N+d-1)//d
    return r

if __name__=="__main__":
    data=json.loads(Path(__file__).with_name("audit.json").read_text())
    start=perf_counter();out=[]
    assert all(P%i for i in range(2,32))
    for c in data["profiles"]:
        r=run(c);out.append(r);print("PASS",c["kind"],r,flush=True)
    assert len(out)==107
    assert sum(r["templates"] for r in out)==298
    assert sum(r["slice_checks"] for r in out)==3626
    assert sum(r["checks"] for r in out)==1534
    print("ALL_OK",len(out),"profiles",perf_counter()-start,"seconds; arithmetic only, not Lean")
