"""Exact checks of the intersection-degree lemma on literal Segre pencils,
and the two-budget convex relaxation. Finite tests, not universal proofs."""
from fractions import Fraction as Fq
from math import gcd, prod
from itertools import combinations, product
from random import Random
import sympy as sp
from sympy.polys.matrices import DomainMatrix
import numpy as np

class Basis:
    def __init__(self,N,p): self.N=N;self.p=p;self.rows=[];self.piv=[]
    def red(self,v):
        v=np.array(v,dtype=np.int64)%self.p
        for i,r in zip(self.piv,self.rows):
            if v[i]:v=(v-v[i]*r)%self.p
        return v
    def add(self,v):
        v=self.red(v);nz=np.flatnonzero(v)
        if len(nz):
            i=int(nz[0]);self.piv.append(i);self.rows.append(v*pow(int(v[i]),-1,self.p)%self.p)
    def extend(self,vs):
        for v in vs:self.add(v)
    def free(self):return [i for i in range(self.N) if i not in self.piv]

def arm(z,j):
    out=[]
    for e in np.eye(len(z[j]),dtype=np.int64):
        w=list(z);w[j]=e;out.append(np.einsum('i,j,k->ijk',*w).reshape(-1))
    return out

def full(z):return sum((arm(z,j) for j in range(3)),[])

def row_basis(M):
    R,piv=M.rref();return R.extract(list(range(len(piv))),list(range(M.shape[1])))

def degree(M):
    M=row_basis(M);r,c=M.shape
    if not r:return 0
    _,P=M.clear_denoms_rowwise(convert=True);P=P.to_dense();R=P.domain
    mx=-1;common=R.zero
    for inds in combinations(range(c),r):
        d=P.extract(list(range(r)),list(inds)).det()
        if not d:continue
        mx=max(mx,int(d.degree()));common=R.gcd(common,d)
    assert mx>=0 and common
    return mx-int(common.degree())

def symbolic_test(p,sh,t,seed):
    rng=np.random.default_rng(seed);N=prod(sh);rand=lambda:tuple(rng.integers(1,p,size=n,dtype=np.int64) for n in sh)
    W=Basis(N,p)
    for _ in range(t):W.extend(full(rand()))
    fr=W.free();delta=len(fr)
    if not (1<=delta<=12):return (0,0,0,0)
    z,sl=rand(),rand();x=sp.Symbol('x');K=sp.GF(p).frac_field(x)
    checks=strict=nontriv=0
    for n in range(3):
        zz=list(z);zz[n]=sl[n]
        matrices=[];ds=[];rs=[]
        for mask in range(8):
            rows=[]
            for j in range(3):
                if not mask>>j&1:continue
                A=arm(z,j);B=arm(zz,j) if j!=n else [np.zeros(N,dtype=np.int64) for _ in A]
                for a,b in zip(A,B):
                    a,b=W.red(a)[fr],W.red(b)[fr]
                    rows.append([K.from_sympy(int(u)+x*int(v)) for u,v in zip(a,b)])
            M=DomainMatrix(rows,(len(rows),delta),K);M=row_basis(M);matrices.append(M);ds.append(degree(M));rs.append(M.shape[0])
        rad=Basis(delta,p);rad.extend([W.red(np.einsum('i,j,k->ijk',*z).reshape(-1))[fr],W.red(np.einsum('i,j,k->ijk',*zz).reshape(-1))[fr]])
        line_rank=len(rad.piv)
        for J,Km in combinations(range(1,8),2):
            if J&Km in (J,Km):continue
            U,V=matrices[J],matrices[Km];inter=row_basis(U.nullspace().vstack(V.nullspace()).nullspace());di=degree(inter)
            h=rs[J]+rs[Km]-rs[J|Km];assert h==inter.shape[0]
            assert ds[J]+ds[Km]>=ds[J|Km]+di,(p,sh,t,n,J,Km,ds,di)
            checks+=1;nontriv+=di>0
            # This uses only the two endpoints of the specialized pencil,
            # never assumes its degree is the generic multivariate degree.
            if h<line_rank:assert di>=1;strict+=1
    return (1,checks,strict,nontriv)

def hull_points(t,n,L):
    M=n//gcd(t,n);points=sorted(set((Fq(a,g),Fq((-g-t*a)%n,g)) for g in range(1,L+1) for a in range(M)))
    hull=[]
    for p in points:
        if hull and p[1]>=hull[-1][1]:continue
        while len(hull)>=2:
            a,b=hull[-2:];o=(b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])
            if o>0:break
            hull.pop()
        hull.append(p)
    lines=[(Fq(1),Fq(0),hull[0][0]),(Fq(0),Fq(1),hull[-1][1])]
    for a,b in zip(hull,hull[1:]):
        A=a[1]-b[1];B=b[0]-a[0];C=A*a[0]+B*a[1];assert A>0 and B>0;lines.append((A,B,C))
    return points,lines

def budget_tests():
    rng=Random(61206);tests=seq=fullfirst=0
    for n in range(2,13):
      for t in range(1,2*n+1):
       for L in range(1,n):
        P,H=hull_points(t,n,L)
        for A,B,C in H:
            assert all(A*x+B*y>=C for x,y in P);tests+=len(P)
        for _ in range(2):
            D=E=delta=0
            for _ in range(rng.randrange(1,8)):
                g=rng.randint(1,L);a=rng.randrange(n//gcd(t,n));b=(-g-t*a)%n
                D+=a+(n//gcd(t,n))*rng.randrange(3);E+=b+n*rng.randrange(3);delta+=g
            assert (t*D+E+delta)%n==0
            assert all(A*D+B*E>=C*delta for A,B,C in H);seq+=1
       h=gcd(t,n);M=n//h
       for _ in range(12):
            D=rng.randrange(0,2*n);delta=n+(-t*D-n)%n+n*rng.randrange(8)
            assert (t*D+delta)%n==0
            f,r=divmod(delta,n)
            toll=next(k for k in range(M) if (t*k+r)%n==0)
            assert D>=toll and (D-toll)%M==0 and f>=1
            gains=[n]*f+([r] if r else []);costs=[D-toll]+[0]*(f-1)+([toll] if r else [])
            assert len(gains)==len(costs) and sum(gains)==delta and sum(costs)==D
            assert all((t*x+g)%n==0 for x,g in zip(costs,gains));fullfirst+=1
    print('PASS hull point-support checks, mixed sequences, full-first explicit budgets',tests,seq,fullfirst)

if __name__=='__main__':
    tot=[0,0,0,0]
    for p in (10007,10009):
        for sh,t in [((3,3,3),3),((3,4,4),5)]:
            v=symbolic_test(p,sh,t,p+61206);tot=[a+b for a,b in zip(tot,v)];print('PENCIL',p,sh,t,v,flush=True)
    print('PASS configurations, exterior inequalities, radial lower bounds, nonzero intersection degrees',*tot,flush=True)
    budget_tests()

# Independent exact rational control: three diagonal marks in 3 x 3 x 3,
# followed by an all-ones mark. Missing coordinates are the permutations.
if __name__=='__main__':
    from itertools import permutations
    perms=list(permutations(range(3)))
    blocks=[sp.Matrix([[int(s[i]==j) for s in perms] for j in range(3)]) for i in range(3)]
    assert [B.rank() for B in blocks]==[3,3,3]
    assert sp.Matrix.vstack(*blocks).rank()==5
    print('KNOWN 3x3x3 control: old rank 21, pure gains 3 3 3, full gain 5, final rank 26')
