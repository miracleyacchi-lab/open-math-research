"""Exact small mixed-Gale checks, integer interpolation and symbolic family identities."""
from pathlib import Path
import sys,itertools
from math import gcd,lcm
import numpy as np
from scan import chord,basecap,envelope3,improve,lower
root=Path(__file__).resolve().parent.parent
prev=root/'mixed-rectangle-row-jet'
if not prev.exists():prev=root/'friedland_mixed_jet'
sys.path.insert(0,str(prev))
from check import rank,null

def arithmetic():
    count=0
    for N in range(1,7):
        for ds in itertools.combinations_with_replacement(range(-3,4),N):
            z=[0]
            for t in ds:z.append(z[-1]+t)
            for i in range(N+1):
                for a,b in [(0,z[-1]),(1,z[-1]),(0,z[-1]+1),(1,z[-1]+2)]:
                    assert z[i]<=chord(a,b,i,N)
                    count+=1
    print('integer interpolation checks',count,'PASS',flush=True)
    for j in range(1,1001):
        u=6*j+1;h=18*j+1;v=(8*j+1)*h;L=u*h;K=(L+2)//3
        S=u+v-2;d=2*K;D=S+d;r=u*v-D;b=8*j-1;n=b*(L-K);t=b*K
        assert L==3*K-2 and K%2==1 and gcd(L,K)==1
        assert S==4*K-4 and D==2*L and r==b*L and n+t==r
        assert gcd(u,h)==1 and lcm(gcd(L,K),gcd(L,r,u),gcd(L,r,v))==L
        assert 4<=u<=v<=n<=(u-1)*(v-1) and 0<t<n and 2<=d<=v-2 and d<=S-2
        assert r*d==t*D and r*(n+S)==u*v*n
        assert 4*(K-2)<2*L and 4*(K-1)==S and L+(L-K-1)>S
        assert basecap(u,v,d,L-1,K-1)==S
        assert improve(u,v,d,L,K)[-1]==0
    print('unbounded family arithmetic j=1..1000 PASS',flush=True)

def actual(u,v,d,L,K,p,rng):
    S=u+v-2;D=S+d;r=u*v-D
    X=rng.integers(0,p,(r,u));Y=rng.integers(0,p,(r,v));G=rng.integers(0,p,(K,L))
    E=np.einsum('ri,rj->rij',X,Y).reshape(r,u*v)%p
    H=null(E,p)
    if H.shape[1]!=D:return False
    F=H.T.reshape(D,u,v);Ks=[]
    for i in range(L):
        K0=null(np.vstack([(F@Y[i]).T,(X[i]@F).T])%p,p)
        if K0.shape[1]!=d:return False
        Ks.append(K0)
    if rank(G,p)!=K:return False
    M=np.vstack([np.hstack([G[a,i]*K0%p for i,K0 in enumerate(Ks)]) for a in range(K)])
    rk=rank(M,p)
    return rk==min(L*d,K*D)

def modular():
    cases=[(4,24,8,22,5),(4,33,13,32,9),(4,36,14,32,9),
           (5,26,9,26,6),(5,37,15,34,9),(5,43,11,43,8),(5,54,23,25,7)]
    for p in (1009,1013):
        rng=np.random.default_rng(2026120625+p);attempts=0
        for u,v,d,L,K in cases:
            old,_,_,new=improve(u,v,d,L,K);lo=lower(u,v,d,L,K)
            assert old>lo and new==lo
            for a in range(1,9):
                if actual(u,v,d,L,K,p,rng):break
            else:raise RuntimeError((p,u,v,d,L,K))
            attempts+=a
            print('actual',p,(u,v,d,L,K),'rank',L*d-lo,'attempt',a,flush=True)
        print('total',p,len(cases),'attempts',attempts,flush=True)

if __name__=='__main__':arithmetic();modular()
