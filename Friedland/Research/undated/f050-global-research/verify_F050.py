"""Fourier block diagonalization and exact first-order recovery.
Only NumPy/Numba, integer mod p. Root-of-unity-free projected test works over any p.
"""
import itertools, math, random, ast, json, sys
import numpy as np
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.parent/'F049'))
from verify_F049 import rank, null, jac
from fourier_probe import ranks

def incidence(sets,r):
    a,b,c=map(len,sets);n=a+b+c
    edges=[[] for _ in range(r)]
    for i,j,k in itertools.product(range(a),range(b),range(c)):
        rho=(sets[0][i]+sets[1][j]+sets[2][k])%r
        edges[rho].append((i,j,k))
    matrices=[]
    for E in edges:
        B=np.zeros((n,len(E)),np.int64)
        for t,(i,j,k) in enumerate(E): B[[i,a+j,a+b+k],t]=1
        matrices.append(B)
    return edges,matrices

def proj(sets,r,p,F):
    E,B=incidence(sets,r);K=[null(M,p) for M in B];L=[null(M.T,p) for M in B];n=sum(map(len,sets))
    # Include the two automatic left relations: they contribute identically zero rows.
    sr=np.cumsum([0]+[x.shape[1] for x in L]);sc=np.cumsum([0]+[x.shape[1] for x in K]);R=np.zeros((sr[-1],sc[-1]),np.int64)
    for rho in range(r):
        if not L[rho].shape[1]:continue
        for sig in range(r):
            if not K[sig].shape[1]:continue
            weights=B[sig].T@F[(rho-sig)%r]%p
            R[sr[rho]:sr[rho+1],sc[sig]:sc[sig+1]]=L[rho].T@B[sig]%p@(weights[:,None]*K[sig]%p)%p
    return R,E,B,K,L

def prime(n):
    if n<2:return False
    return all(n%d for d in range(2,math.isqrt(n)+1))
def field_for_r(r):
    k=1
    while True:
        p=k*r+1
        if p>100 and prime(p):
            fs=[i for i in range(2,r+1) if r%i==0 and prime(i)]
            for t in range(2,p):
                z=pow(t,k,p)
                if all(pow(z,r//f,p)!=1 for f in fs):return p,z
        k+=1

def actual_audit(sets,r,seed):
    a,b,c=map(len,sets);n=a+b+c;p,zeta=field_for_r(r)
    rng=np.random.default_rng(seed);F=rng.integers(0,p,(r,n),dtype=np.int64)
    R,E,B,K,L=proj(sets,r,p,F);s0=sum(rank(M,p) for M in B);s1=rank(R,p)
    A=np.array([v for vs in sets for v in vs],np.int64)
    chars=np.array([[pow(zeta,(i*j)%r,p) for j in range(r)] for i in range(r)],np.int64)
    C0=chars[:,A];C1=C0*(chars@F%p)%p
    def build(C):return jac(C[:,:a],C[:,a:a+b],C[:,a+b:],p).T
    J0=build(C0);Jp=build((C0+C1)%p);Jm=build((C0-C1)%p);J1=(Jp-Jm)*pow(2,-1,p)%p
    K0=null(J0,p);L0=null(J0.T,p);proj_direct=L0.T@J1%p@K0%p
    assert rank(J0,p)==s0;assert rank(proj_direct,p)==s1,(sets,p,s1,rank(proj_direct,p))
    # actual affine factor deformation has rank at least the certified rank at some eps.
    best=0
    for ep in (1,2,3):
        best=max(best,rank(build((C0+ep*C1)%p),p))
        if best>=s0+s1:break
    assert best>=s0+s1
    print('DIRECT_AUDIT',a,b,c,r,p,'initial',s0,'first',s1,'actual',best,'total',a*b*c,flush=True)
    return s0,s1,best

if __name__=='__main__':
    rec=[]
    for idx,line in enumerate(Path(__file__).with_name('probe.log').read_text().splitlines()):
        key=ast.literal_eval(line[:line.index(')')+1]);a,b,c,r=key;sets=ast.literal_eval(line[line.index('[['):]);rec.append((key,sets))
        for p in (1009,1013):
            rng=np.random.default_rng(5000+idx);n=a+b+c;best=0
            for k in range(3):
                F=rng.integers(0,p,(r,n),dtype=np.int64);R,E,B,K,L=proj(sets,r,p,F);s0=sum(rank(M,p) for M in B);s1=rank(R,p);best=max(best,s1)
                if s0+s1==a*b*c:break
            # S(H) recovers H from pairs and kills part sums, verify each kernel basis.
            for M,N in zip(B,K):
                for u in N.T:
                    H=(M*u[None,:])@M.T%p
                    assert np.all(np.diag(H)==0)
                    assert np.all(H@np.ones(n,dtype=np.int64)%p==0)
                    assert np.any(H)
            print('FOURIER_LIFT',a,b,c,r,p,'initial',s0,'deficit',a*b*c-s0,'first',best,'certified',s0+best,'tries',k+1,flush=True)
        if a*b*c<=600:actual_audit(sets,r,5000+idx)
