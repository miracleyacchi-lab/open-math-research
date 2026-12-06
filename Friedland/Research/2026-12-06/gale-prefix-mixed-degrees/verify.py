"""Replay exact local certificates and independently audit new arithmetic routines."""
from pathlib import Path
import sys,random
import numpy as np
from prefix import step,cap,refined,lower,prefix
from mixed_degree import least_full,combined,possible
root=Path(__file__).resolve().parent.parent
prev=root/'mixed-rectangle-row-jet'
if not prev.exists():prev=root/'friedland_mixed_jet'
sys.path.insert(0,str(prev))
from check import rank,null

def arithmetic():
    rng=random.Random(2026120626)
    for _ in range(20000):
        states={y:rng.randrange(0,11) for y in rng.sample(range(31),rng.randrange(1,20))}
        candidates=[(x,rng.randrange(0,16)) for x in sorted(rng.sample(range(51),rng.randrange(1,30)))]
        ans={}
        for x,U in candidates:
            opts=[x-y for y,s in states.items() if s<=x-y<=U]
            if opts:ans[x]=min(opts)
        assert step(states,candidates)==ans
    for _ in range(20000):
        L=rng.randrange(1,50);P=rng.randrange(0,100);F=rng.randrange(0,100);mod=rng.randrange(1,55)
        lo=rng.randrange(0,2);hi=rng.randrange(lo,60)
        expected=next((a for a in range(1,mod+1) if any((L*a+P*b+F)%mod==0 for b in range(lo,hi+1))),None)
        assert least_full(L,P,F,mod,lo,hi)==expected
    print('step brute comparisons 20000 PASS; mixed residue comparisons 20000 PASS',flush=True)

def actual(u,v,d,L,K,p,rng):
    S=u+v-2;D=S+d;r=u*v-D
    X=rng.integers(0,p,(r,u));Y=rng.integers(0,p,(r,v));G=rng.integers(0,p,(K,L))
    E=np.einsum('ri,rj->rij',X,Y).reshape(r,u*v)%p
    H=null(E,p)
    if H.shape[1]!=D:return None
    F=H.T.reshape(D,u,v);Ks=[]
    for i in range(L):
        K0=null(np.vstack([(F@Y[i]).T,(X[i]@F).T])%p,p)
        if K0.shape[1]!=d:return None
        Ks.append(K0)
    if rank(G,p)!=K:return None
    M=np.vstack([np.hstack([G[a,i]*K0%p for i,K0 in enumerate(Ks)]) for a in range(K)])
    return rank(M,p)

def gains(p,rng):
    # Check the exact mixed-tangent decomposition on literal finite matrices.
    # No inference of a generic divisibility statement from an arbitrary sample.
    count=0
    for u,v,n,L,P in [(4,5,2,3,2),(4,6,3,4,3),(5,6,3,5,4),(5,7,4,5,3)]:
        for _ in range(5):
            r=L+P
            X=rng.integers(0,p,(r,u));Y=rng.integers(0,p,(r,v));Z=rng.integers(0,p,(L,n))
            unit=[np.eye(a,dtype=np.int64) for a in (u,v,n)]
            def tri(a,b,c):return np.einsum('i,j,k->ijk',a,b,c).ravel()%p
            def arms(i):return [np.array([tri(a,Y[i],Z[i]) for a in unit[0]]),np.array([tri(X[i],b,Z[i]) for b in unit[1]]),np.array([tri(X[i],Y[i],c) for c in unit[2]])]
            old=np.vstack([a for i in range(L-1) for a in arms(i)]+[np.array([tri(X[i],Y[i],c) for c in unit[2]]) for i in range(L,r)])
            rho=rank(old,p);A=arms(L-1);q=rank(np.vstack([old,*A]),p)-rho
            lam=[rank(np.vstack([old,a]),p)-rho for a in A]
            assert rank(np.vstack([old,tri(X[L-1],Y[L-1],Z[L-1])]),p)==rho+1
            assert sum(lam)>=q+2 and all(0<x<=s for x,s in zip(lam,(u,v,n)))
            # The average lower bound applies to the generic maximum pure-arm gain,
            # not to a fixed arbitrary sample, so only the shared-line identity is checked.
            count+=1
    print('literal common-radial arm-gain checks',p,count,'PASS',flush=True)

def modular():
    cases=[(4,39,10,38,7),(4,27,17,8,3),(4,30,11,30,8),(5,14,9,14,5),
           (5,36,26,10,4),(7,41,34,14,6),(9,32,23,32,12),(5,102,45,10,3),(5,116,51,10,3)]
    for p in (1009,1013):
        rng=np.random.default_rng(2026120626+p);attempts=0
        for u,v,d,L,K in cases:
            lo=lower(u,v,d,L,K);old,new=combined(u,v,d,L,K)
            assert new==lo and cap(u,v,d,L,K)>lo
            for a in range(1,9):
                R=actual(u,v,d,L,K,p,rng)
                if R==L*d-lo:break
            else:raise RuntimeError((p,u,v,d,L,K,R))
            attempts+=a
            print('actual',p,(u,v,d,L,K),'rank',R,'attempt',a,flush=True)
        print('total',p,len(cases),'attempts',attempts,flush=True)
        gains(p,rng)
if __name__=='__main__':arithmetic();modular()
