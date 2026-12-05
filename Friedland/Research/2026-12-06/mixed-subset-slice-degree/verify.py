"""Literal modular rank tests for all mixed-arm subsets; no genericity inferred
from deficient finite samples. Also exact specialized-line Pluecker degrees via
polynomial Smith divisors. Not a formal proof of the general geometry."""
import numpy as np
from itertools import product
from math import prod
import sympy as S
from sympy.polys.matrices import DomainMatrix
from sympy.matrices.normalforms import smith_normal_form

class Basis:
    def __init__(self,n,p):self.n=n;self.p=p;self.rows=[];self.piv=[]
    def reduce(self,v):
        v=np.array(v,dtype=np.int64)%self.p
        for j,row in zip(self.piv,self.rows):
            if v[j]:v=(v-v[j]*row)%self.p
        return v
    def add(self,v):
        v=self.reduce(v);nz=np.flatnonzero(v)
        if not len(nz):return 0
        j=int(nz[0]);self.rows.append(v*pow(int(v[j]),-1,self.p)%self.p);self.piv.append(j);return 1
    def extend(self,vs):return sum(self.add(v) for v in vs)
    def rank(self):return len(self.rows)
    def copy(self):
        B=Basis(self.n,self.p);B.rows=self.rows.copy();B.piv=self.piv.copy();return B

def arm(z,j):
    out=[]
    for q in np.eye(len(z[j]),dtype=np.int64):
        w=list(z);w[j]=q;out.append(np.einsum('i,j,k->ijk',*w).reshape(-1))
    return out

def slice_rows(z,k):
    i,j=[i for i in range(3) if i!=k]
    for e,f in product(np.eye(len(z[i]),dtype=np.int64),np.eye(len(z[j]),dtype=np.int64)):
        w=list(z);w[i]=e;w[j]=f;yield np.einsum('i,j,k->ijk',*w).reshape(-1)

def full(z):return sum((arm(z,i) for i in range(3)),[])
def random_point(sh,p,rng):return tuple(rng.integers(1,p,size=n,dtype=np.int64) for n in sh)
def axes(mask):return [j for j in range(3) if mask>>j&1]

def pencil_degree(W,C,L):
    # Constant quotient is a fixed injective coordinate chart on the quotient.
    # Independent original rows are enough to recover the rational row space.
    p=W.p; x=S.symbols('x'); D=S.GF(p).poly_ring(x); F=S.GF(p).frac_field(x)
    fr=[i for i in range(W.n) if i not in W.piv]
    if not fr or not C:return 0,0
    C=np.array([W.reduce(v)[fr] for v in C]);L=np.array([W.reduce(v)[fr] for v in L]);M=S.Matrix(C.tolist())+x*S.Matrix(L.tolist())
    inds=DomainMatrix.from_Matrix(M.T).convert_to(F).rref()[1]
    if not inds:return 0,0
    C=C[list(inds)].copy();L=L[list(inds)].copy()
    # Row-reduce leading terms by unimodular operations; all degrees <=1.
    while True:
        deg=[int(np.any(l)) for l in L]; lead=np.array([L[i] if deg[i] else C[i] for i in range(len(C))]);order=sorted(range(len(C)),key=lambda i:deg[i]);dep=None
        co=[];piv=[];vals=[]
        for i in order:
            v=lead[i].copy();q=np.zeros(len(C),dtype=np.int64);q[i]=1
            for j,r,z in zip(piv,vals,co):
                if v[j]:h=int(v[j]);v=(v-h*r)%p;q=(q-h*z)%p
            nz=np.flatnonzero(v)
            if not len(nz):dep=(i,q);break
            j=int(nz[0]);k=pow(int(v[j]),-1,p);piv.append(j);vals.append(v*k%p);co.append(q*k%p)
        if dep is None:break
        i,q=dep;assert q[i]==1 and deg[i]==1
        c=np.zeros(len(fr),dtype=np.int64);l=c.copy()
        for j,z in enumerate(q):
            if z:
                if deg[j]:c=(c+z*C[j])%p;l=(l+z*L[j])%p
                else:l=(l+z*C[j])%p
        assert not np.any(l) and np.any(c)
        C[i]=c;L[i]=l
    sn=smith_normal_form(S.Matrix(C.tolist())+x*S.Matrix(L.tolist()),domain=D)
    gcddeg=sum(S.Poly(sn[i,i],x,modulus=p).degree() for i in range(len(C)))
    return len(C),sum(deg)-gcddeg

def check(sh,t,p,rng,symbolic=False):
    N=prod(sh);Z=[random_point(sh,p,rng) for _ in range(t)];z=random_point(sh,p,rng);slopes=random_point(sh,p,rng)
    W=Basis(N,p);W.extend(v for w in Z for v in full(w));delta0=N-W.rank(); Bs=[];g=[]
    for mask in range(8):
        B=W.copy();B.extend(v for j in axes(mask) for v in arm(z,j));Bs.append(B);g.append(B.rank()-W.rank())
    Slices=[]
    for k in range(3):
        B=W.copy();B.extend(slice_rows(z,k));Slices.append(B.rank()==N)
    if delta0==0:return (0,)*6
    rad=Bs[1].copy() # actual new radial direction is not in W on these samples
    assert W.copy().add(np.einsum('i,j,k->ijk',*z).reshape(-1))==1
    ranktests=starchecks=degreechecks=edgetests=saturated=0
    for mask in range(1,8):
        for n in range(3):
            base=W.copy()
            if mask>>n&1:base.extend(arm(z,n))
            Eupper=g[mask]-(g[1<<n] if mask>>n&1 else 0)
            E=Eupper
            if symbolic:
                zz=list(z);zz[n]=slopes[n];mv=[j for j in axes(mask) if j!=n];r,E=pencil_degree(base,sum((arm(z,j) for j in mv),[]),sum((arm(zz,j) for j in mv),[]))
                assert r==Eupper,(sh,t,p,mask,n,r,Eupper)
                assert 0<=E<=Eupper
                degreechecks+=1
            for j in axes(mask):
                if n==j:continue
                k=3-n-j;B=Bs[mask].copy();T=Bs[mask].copy();T.extend(slice_rows(z,k));deltaS=N-T.rank()
                # Literal star of old marked j-factors. All old vectors used;
                # redundant arms are harmless. Two known independent n-directions.
                for l,w in enumerate(Z):
                    u=list(z);u[j]=w[j];gain=B.extend(arm(u,n));assert gain<=sh[n]-2
                    starchecks+=1
                assert B.rank()==T.rank()
                assert N-Bs[mask].rank()-deltaS <= (sh[n]-2)*E,(sh,t,p,mask,n,j,E)
                ranktests+=1;saturated+=deltaS==0 and N-Bs[mask].rank()>0
    # Rank lattice and pair rank constraints.
    for i,j in [(0,1),(0,2),(1,2)]:
        k=3-i-j;gij=g[(1<<i)|(1<<j)];gi=g[1<<i];gj=g[1<<j]
        assert max(gi,gj,g[7]-g[1<<k]+1)<=gij<=min(g[7],gi+gj-1)
        if Slices[k]:
            assert delta0<= (sh[i]-1)*gij-(sh[i]-2)*gi
            assert delta0<= (sh[j]-1)*gij-(sh[j]-2)*gj
        ranktests+=1
    if symbolic:
        # Compute degree in the new n-factor for all subsets, and verify the
        # wedge-addition growth inequalities on the SAME pencil for each n.
        for n in range(3):
            ds=[0]*8
            zz=list(z);zz[n]=slopes[n]
            for mask in range(1,8):
                B=W.copy();mv=[j for j in axes(mask) if j!=n]
                if mask>>n&1:B.extend(arm(z,n))
                _,ds[mask]=pencil_degree(B,sum((arm(z,j) for j in mv),[]),sum((arm(zz,j) for j in mv),[]))
            for mask in range(8):
                for j in range(3):
                    if mask>>j&1:continue
                    mm=mask|1<<j;assert ds[mm]<=ds[mask]+(0 if j==n else g[mm]-g[mask]);edgetests+=1
    return (1,ranktests,starchecks,degreechecks,edgetests,saturated)

if __name__=='__main__':
    total=np.zeros(6,dtype=np.int64)
    for p in (10007,10009):
        rng=np.random.default_rng(p+61206)
        for sh in [(3,3,3),(3,4,4),(3,5,5),(4,4,4),(4,5,6),(5,5,5),(5,6,7),(5,8,9),(6,7,8)]:
            r=(prod(sh)+sum(sh)-3)//(sum(sh)-2)
            for t in sorted({max(sh),max(max(sh),r-1)}):
                total+=check(sh,t,p,rng,False)
        # Exact line-degree tests in small ambient spaces, including the
        # known defective 3x3x3 case at four full tangents.
        for sh,t in [((3,3,3),3),((3,4,4),4),((3,5,5),5)]:
            ans=check(sh,t,p,rng,True);total+=ans;print('SYMBOLIC PASS',p,sh,t,ans,flush=True)
    print('PASS configs,rank inequalities,star additions,line degrees,degree-edge inequalities,saturated positive slices',*total,flush=True)
