"""Exact prime-field audit of the indicator-Cauchy enlarged Gale construction.
Actual rank-one factors use split-spectrum endomorphisms of ker(beta).
"""
from pathlib import Path
import sys, importlib.util
import numpy as np
from collections import Counter
root=Path(__file__).resolve().parent.parent
prev=root/'mixed-rectangle-row-jet'
if not prev.exists():prev=root/'friedland_mixed_jet'
spec=importlib.util.spec_from_file_location('mixed_previous',prev/'check.py')
mod=importlib.util.module_from_spec(spec);sys.modules[spec.name]=mod;spec.loader.exec_module(mod)
rank,null,rr=mod.rank,mod.null,mod.rr
from explore import local

def inv(A,p):
    n=len(A); R,P=rr(np.hstack((A,np.eye(n,dtype=np.int64))),p)
    assert np.array_equal(P,np.arange(n))
    return R[:,n:]

def params(u,v,d,L,K):
    c=min(u-3,v-d-1);f=d+c+1;A=u-3-c;D=u+v-2+d
    sizes=np.array([v//f+int(j<v%f) for j in range(f)])
    cap=np.minimum(sizes,np.maximum(0,L-K*(sizes+1)))
    ns=np.zeros(f,np.int64);left=L
    for bounds in (cap,sizes):
        for j in range(f):
            z=min(left,int(bounds[j]-ns[j]));ns[j]+=z;left-=z
    assert left==0
    R=sum(min(L-int(nj),K*(int(mj)+1)) for mj,nj in zip(sizes,ns))
    assert min(L*d,R+K*A)==local(u,v,d,L,K)
    groups=np.repeat(np.arange(f),sizes)
    start=np.r_[0,np.cumsum(sizes)];ids=np.concatenate([np.arange(start[j],start[j]+ns[j]) for j in range(f)])
    return c,f,A,D,sizes,groups,ids,R

def stack_maps(Ks,G,p):
    return np.vstack([np.hstack([G[a,i]*B%p for i,B in enumerate(Ks)]) for a in range(len(G))])

def graph_witness(u,v,d,L,K,p,rng,literal=False):
    c,f,A,D,sizes,groups,ids,R=params(u,v,d,L,K)
    F=(np.arange(f)[:,None]==groups[None,:]).astype(np.int64)
    nodes=rng.choice(p,v,replace=False); w=rng.choice(p,f,replace=False)[groups]
    G=rng.integers(0,p,(K,L),dtype=np.int64)
    # actual endomorphisms of ker(beta), with distinct split eigenvalues
    ev=np.eye(v,dtype=np.int64);eu=np.eye(u,dtype=np.int64);g0=ev[-1]
    ker=ev[:-1].T-ev[-1][:,None]
    X=[];Y=[];ops=[]
    for i in range(v):
        X.append(w[i]*eu[0]+nodes[i]*eu[1]+eu[2]);Y.append(ev[i])
    for h in range(u-3):
        for _ in range(10):
            mix=rng.integers(0,p,(v-1,v-1),dtype=np.int64)
            if rank(mix,p)==v-1:break
        else:return None
        eigbasis=ker@mix%p
        B=np.column_stack((eigbasis,g0));Bi=inv(B,p)
        eig=rng.choice(np.arange(2,p,dtype=np.int64),v-1,replace=False)
        Lh=(eigbasis*eig[None,:])@Bi[:-1]%p
        Lh=(Lh+np.outer(ker@rng.integers(0,p,v-1)%p,Bi[-1]))%p
        assert not np.any(Lh.sum(axis=0)%p)
        assert np.array_equal(Lh@eigbasis%p,eigbasis*eig[None,:]%p)
        ops.append(Lh)
        for j in range(v-1):
            X.append(eu[3+h]+eig[j]*eu[0]);Y.append(eigbasis[:,j])
        if h<c:
            X.append(eu[0]+eu[3+h]);Y.append(inv((ev-Lh)%p,p)@g0%p)
    for y in null(F,p).T:
        X.append(eu[0]);Y.append(y)
    X,Y=np.array(X)%p,np.array(Y)%p
    assert len(X)==u*v-D
    # Build actual H in its graph coordinate chart: R in F, Q free, A constants.
    HH=np.zeros((D,u,v),np.int64)
    HH[:f,0]=F;HH[f:f+v,1]=ev
    HH[:,2]=(-HH[:,0]*w-HH[:,1]*nodes)%p
    for h,Lh in enumerate(ops):
        HH[:,h+3]=-HH[:,0]@Lh%p
        if h<c:HH[:,h+3]=(HH[:,h+3]-(HH[:,0]@g0)[:,None])%p
        else:HH[f+v+h-c,h+3]=1
    assert not np.any(np.einsum('ri,hij,rj->rh',X,HH,Y)%p)
    # The enlarged T_i before the c independent cuts; actual K_i after them.
    Ts=[];Ks=[]
    for i in ids:
        J=np.flatnonzero(np.arange(f)!=groups[i]);n=len(J);T=np.zeros((D,n),np.int64)
        T[J,np.arange(n)]=1
        den=(nodes[i]-nodes)%p;den[i]=1
        slope=np.array([int(w[j]-w[i])*pow(int(den[j]),-1,p)%p for j in range(v)])
        slope[i]=0
        T[f:f+v]=(F[J].T*slope[:,None])%p
        for h in range(A):T[f+v+h]=(F[J]@ops[c+h][:,i])%p
        cuts=np.array([(F[J]@(g0+ops[h][:,i]))%p for h in range(c)],dtype=np.int64).reshape(c,n)
        B=T@null(cuts,p)%p
        if B.shape[1]!=d:return None
        assert not np.any(np.vstack([(HH@Y[i]).T,(X[i]@HH).T])@B%p)
        Ts.append(T);Ks.append(B)
    expanded=rank(stack_maps(Ts,G,p),p)
    expected=min(L*(f-1),R+K*A)
    if expanded!=expected:return None
    actual=rank(stack_maps(Ks,G,p),p)
    if actual<min(L*d,expected):return None
    if literal:
        # Independent radial nullspace and original tangent conditions, no graph formulas.
        E=np.einsum('ri,rj->rij',X,Y).reshape(len(X),u*v)
        H0=null(E,p).T.reshape(-1,u,v)
        assert len(H0)==D
        B=[]
        for i in ids:
            Ki=null(np.vstack([(H0@Y[i]).T,(X[i]@H0).T])%p,p)
            assert Ki.shape[1]==d;B.append(Ki)
        assert rank(stack_maps(B,G,p),p)==actual
    return expanded,actual

def arithmetic_audit():
    # Check greedy distribution against exhaustive enumeration of selected counts.
    from itertools import product
    cnt=0
    for v in range(4,13):
      for f in range(2,v+1):
       sizes=[v//f+int(j<v%f) for j in range(f)]
       all_ns=list(product(*[range(m+1) for m in sizes]))
       for K in range(1,5):
        for L in range(K,v+1):
         R=sum(min(L,K*(m+1)) for m in sizes)
         C=sum(min(m,max(0,L-K*(m+1))) for m in sizes)
         best=max(sum(min(L-n,K*(m+1)) for m,n in zip(sizes,ns)) for ns in all_ns if sum(ns)==L)
         assert R-max(0,L-C)==best
         cnt+=1
    print('greedy exact count allocation comparisons',cnt,flush=True)

if __name__=='__main__':
    arithmetic_audit()
    cases=[(4,5,2,5,2),(4,8,3,7,2),(5,12,4,9,2),(5,20,10,11,3),(5,36,15,18,5),(5,42,18,7,2),(5,46,21,10,3),(6,36,14,27,7),(5,96,45,16,5),(6,12,9,12,5),(8,12,10,12,5),(7,15,10,14,4),(5,60,20,35,4),(5,60,30,40,13),(5,50,20,11,3),(5,50,18,28,7),(5,100,40,7,2)]
    for p in (1009,1013):
        rng=np.random.default_rng(2026120623+p);C=Counter()
        for index,case in enumerate(cases):
            u,v,d,L,K=case
            for attempt in range(1,13):
                res=graph_witness(*case,p,rng,literal=index<8)
                if res is not None:break
            else:raise RuntimeError(('no certificate',p,case))
            C['actual_graphs']+=1;C['attempts']+=attempt;C['literal_checks']+=index<8
            C['above_min_axis']+=L>u;C['maximum_rank']+=res[1]==min(L*d,K*(u+v-2+d))
            print('actual',p,case,'enlarged',res[0],'actual',res[1],'bound',local(*case),'attempt',attempt,flush=True)
        print('total',p,dict(C),flush=True)
