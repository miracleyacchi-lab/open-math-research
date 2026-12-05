"""Primitive Pluecker degree on a specialized GF(p) affine line in one z_i.
Compute with a polynomial Smith divisor and independent leading rows.
This is a consistency check, not an assertion of generic multivariate degrees.
"""
import numpy as np
import sympy as S
from sympy.polys.matrices import DomainMatrix
from sympy.matrices.normalforms import smith_normal_form
from verify import Basis,arm
x=S.symbols('x');p=10007
D=S.GF(p).poly_ring(x);F=S.GF(p).frac_field(x)

def degree(W, const, lin):
    fr=[i for i in range(W.n) if i not in W.piv]
    if not fr:return 0
    C=np.array([W.reduce(v)[fr] for v in const],dtype=np.int64)
    L=np.array([W.reduce(v)[fr] for v in lin],dtype=np.int64)
    M=S.Matrix(C.tolist())+x*S.Matrix(L.tolist())
    inds=DomainMatrix.from_Matrix(M.T).convert_to(F).rref()[1]
    if not inds:return 0
    C=C[list(inds)].copy();L=L[list(inds)].copy()
    # Polynomial row operations preserve exterior tuple up to nonzero constant.
    while True:
        deg=[int(np.any(l)) for l in L]; B=Basis(len(fr),p)
        lead=np.array([L[i] if deg[i] else C[i] for i in range(len(C))],dtype=np.int64)
        # Find a dependence of the leading row vectors, preferring degree 1
        # as the row replaced (constant rows independent).
        order=sorted(range(len(C)),key=lambda i:deg[i]); dep=None
        co=[]; piv=[]; vals=[]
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
    M=S.Matrix(C.tolist())+x*S.Matrix(L.tolist())
    sn=smith_normal_form(M,domain=D)
    g=sum(S.Poly(sn[i,i],x,modulus=p).degree() for i in range(len(C)))
    return sum(deg)-g

def test(shape,t,rng):
    a,b,c=shape;N=a*b*c
    Z=[tuple(rng.integers(0,p,size=n,dtype=np.int64) for n in shape) for _ in range(t)]
    slopes=[rng.integers(0,p,size=c,dtype=np.int64) for _ in Z]
    def const(i):
        B=Basis(N,p)
        for j,z in enumerate(Z):
            for ax,n in enumerate(shape):
                if i==j and ax!=2:continue
                B.extend(arm(*z,n,ax))
        return B
    Bs=[const(i) for i in range(t)]
    pencils=[]
    for i,z in enumerate(Z):
        w=(z[0],z[1],slopes[i]);pencils.append((arm(*z,a,0)+arm(*z,b,1),arm(*w,a,0)+arm(*w,b,1)))
    Ds=[degree(B,*pen) for B,pen in zip(Bs,pencils)]
    orig=Ds.copy(); W=Basis(N,p)
    for z in Z:
        for ax,n in enumerate(shape):W.extend(arm(*z,n,ax))
    delta=N-W.rank();steps=0;costs=0
    for i in range(a):
      for j in range(b):
        if i==j:continue
        vs=arm(Z[i][0],Z[j][1],Z[0][2],c)
        gain=W.extend(vs)
        if not gain:continue
        assert gain<=c-2;steps+=1
        for k in range(t):
            Bs[k].extend(vs)
            dnew=degree(Bs[k],*pencils[k]);assert dnew<=Ds[k],(shape,t,k,Ds[k],dnew)
            if k in (i,j):assert dnew<Ds[k],(shape,t,i,j,k,Ds[k],dnew);costs+=1
            Ds[k]=dnew
    assert W.rank()==N and not any(Ds)
    print('PASS',shape,t,'delta',delta,'line degrees',orig,'positive steps',steps,'endpoint decreases',costs,flush=True)

if __name__=='__main__':
    rng=np.random.default_rng(61206)
    for sh,t in [((3,3,3),3),((3,3,3),4),((3,4,4),4),((3,5,5),5),((3,5,5),6),((4,4,4),4)]:test(sh,t,rng)
