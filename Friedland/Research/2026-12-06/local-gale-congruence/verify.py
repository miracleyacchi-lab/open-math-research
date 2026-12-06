"""Exact audits for the balanced indicator and local congruence criteria."""
from math import gcd,lcm
from pathlib import Path
from itertools import combinations
from collections import Counter
import sys,importlib.util
import numpy as np
from explore import balanced,residue_ok,round_local

root=Path(__file__).resolve().parent.parent
prev=root/'mixed-rectangle-row-jet'
if not prev.exists():prev=root/'friedland_mixed_jet'
spec=importlib.util.spec_from_file_location('mixed_previous',prev/'check.py')
mod=importlib.util.module_from_spec(spec);sys.modules[spec.name]=mod;spec.loader.exec_module(mod)
rank,null=mod.rank,mod.null

def partitions(n,k,lo=1):
    if k==1:
        if n>=lo:yield (n,)
        return
    for m in range(lo,n//k+1):
        for tail in partitions(n-m,k-1,m):yield (m,)+tail

def sums(sizes,L,K):
    g=sum(min(L,K*(m+1)) for m in sizes)
    h=sum(min(L,(K+1)*m+K) for m in sizes)
    return g,h

def arithmetic():
    count=0
    for v in range(2,15):
      for f in range(1,v+1):
        a,b=divmod(v,f);bal=(a,)*(f-b)+(a+1,)*b
        ps=list(partitions(v,f))
        for L in range(1,v+1):
          for K in range(1,L+1):
            g,h=sums(bal,L,K)
            for sizes in ps:
                gg,hh=sums(sizes,L,K)
                assert gg<=g and hh<=h
                count+=1
    print('balanced partition comparisons',count,'PASS',flush=True)
    count=0
    for a in range(1,25):
      for z in range(-12,26):
        for m in range(1,19):
          for upper in (0,1,2,7,15):
            for pos in (False,True):
              assert residue_ok(a,z,m,upper,pos)==any((a*b+z)%m==0 for b in range(int(pos),upper+1))
              count+=1
    print('least residue comparisons',count,'PASS',flush=True)
    for j in range(4,4001,4):
        u=3*j+1;v=17*j+6;S=u+v-2;d=10*j+5;D=S+d;r=u*v-D
        L=6*j+2;K=2*j+1;b=(17*j-4)//2;n=b*(4*j+1);t=b*K
        assert D==5*L and d==5*K and gcd(L,K)==1 and r==b*L and r-n==t
        assert 5<=u<=v<=n<=(u-1)*(v-1) and 0<t<n and 2<=d<=v-2
        assert r*(n+S)==u*v*n and L*d==K*D and r*d==t*D
        cap=L*d-balanced(u,v,d,L,K);g=lcm(gcd(L,K),gcd(L,r,u),gcd(L,r,v))
        assert cap==4*j+2 and g==L>cap and round_local(u,v,d,L,K,cap)==0
        G=lcm(gcd(r,u),gcd(r,v),gcd(r,n));B=5*(j+1)*b
        assert b%2==0 and gcd(u,v)==1 and G<=u*b<min(B,b*cap)
        assert (u-3)*(D//d)<D%d and d+u-2<v
        assert 3*K>L and j*L>(3*j-1)*K and (3*j-1)<=u<3*j+2
    print('symbolic family j=4,8,...,4000 (1000) PASS',flush=True)

def actual(u,v,d,L,K,p,rng):
    S=u+v-2;D=S+d;r=u*v-D
    X=rng.integers(0,p,(r,u),dtype=np.int64);Y=rng.integers(0,p,(r,v),dtype=np.int64)
    H=null(np.einsum('ri,rj->rij',X,Y).reshape(r,u*v),p).T.reshape(-1,u,v)
    if len(H)!=D:return None
    Ks=[]
    for i in range(L):
        B=null(np.vstack([(H@Y[i]).T,(X[i]@H).T])%p,p)
        if B.shape[1]!=d:return None
        Ks.append(B)
    G=rng.integers(0,p,(K,L),dtype=np.int64)
    if rank(G,p)!=K:return None
    mat=np.vstack([np.hstack([G[a,i]*B%p for i,B in enumerate(Ks)]) for a in range(K)])
    return rank(mat,p)

if __name__=='__main__':
    arithmetic()
    cases=[(4,9,6,9,3),(5,49,18,35,9),(5,63,24,15,4),(5,184,33,20,3),(13,74,45,26,9)]
    for p in (1009,1013):
        rng=np.random.default_rng(20261206+p);cnt=Counter()
        for u,v,d,L,K in cases:
            S=u+v-2;D=S+d;cap=L*d-balanced(u,v,d,L,K);base=max(0,L*d-K*D)
            assert cap>base and round_local(u,v,d,L,K,cap)==base
            for a in range(1,7):
                z=actual(u,v,d,L,K,p,rng)
                if z==min(L*d,K*D):break
            else:raise RuntimeError(('no witness',u,v,d,L,K,p,z))
            print('actual',p,(u,v,d,L,K),'rank',z,'target',min(L*d,K*D),'attempt',a,flush=True)
            cnt['cases']+=1;cnt['attempts']+=a
        print('total',p,dict(cnt),flush=True)
