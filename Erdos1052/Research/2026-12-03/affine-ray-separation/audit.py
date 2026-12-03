"""Exact algebraic controls for affine-ray separation; not a proof by sampling."""
import json, random, math
from fractions import Fraction
from functools import reduce
from itertools import product
import sympy as sp

rng=random.Random(105220261203)
u,v,z=sp.symbols('U V E')

def strip(n):
    n=abs(n)
    assert n>0
    for p in (2,5):
        while n%p==0: n//=p
    return n

def vp(n,p):
    n=abs(n); assert n
    a=0
    while n%p==0: n//=p; a+=1
    return a

def ns(n,p): return Fraction(1,p**vp(n,p))

def polycase(r,s,idx):
    k=r+s
    starts=rng.sample(list(range(3,60,2)),k)
    ds=[rng.randrange(0,12) for _ in starts]
    ds[0]=0
    M=rng.choice([1,2,5,10])
    C,D=rng.choice([1,2,3,5,7]),rng.choice([1,2,3,5,11])
    ca,ce=2**rng.randrange(0,5),5**rng.randrange(0,4)
    f=C*sp.prod(c*M*u*v-z-d for c,d in zip(starts[:r],ds[:r]))-ca*u**k-1
    g=D*sp.prod(c*M*u*v-z-d for c,d in zip(starts[r:],ds[r:]))-ce*v**k-1
    R=sp.Poly(sp.resultant(f,g,z),u,v)
    assert not R.is_zero
    R0=sp.Poly(R.as_expr().subs(u,0),v)
    assert R0.degree()==k*r
    # Normalize the overall sign to the standard ordered Sylvester determinant.
    expected=(C*(-1)**r)**s*(-ce)**r
    assert abs(R0.LC())==abs(expected)
    if R0.LC()!=expected: R=-R
    assert sp.Poly(R.as_expr().subs(u,0),v).LC()==expected
    coeff=[(int(i),int(j),int(a)) for (i,j),a in R.terms()]
    assert max(max(i,j) for i,j,_ in coeff)<=k*k
    probes=[]
    for U,V in [(0,0),(0,1),(0,7),(1,1),(2,5),(4,25),(8,5),(16,125)]:
        probes.append([U,V,int(R.eval({u:U,v:V}))])
    return dict(r=r,s=s,index=idx,starts=starts,delta=ds,M=M,C=C,D=D,ca=ca,ce=ce,coefficients=coeff,probes=probes)

def main():
    affine=0; offset=0
    for _ in range(800):
        k=rng.randrange(1,7); H=rng.randrange(1,14); T=rng.randrange(0,9)
        U,V=2**H,5**T
        starts=rng.sample(list(range(3,200,2)),k)
        values=[]
        for c in starts:
            # Different order of prime powers, every multiplier even.
            # Product exactly 2^H*5^T. Some choices of t are zero.
            L=rng.randrange(1,H+1)
            cuts=sorted(rng.sample(range(1,H),L-1)) if L>1 else []
            hh=[b-a for a,b in zip([0]+cuts,cuts+[H])]
            tt=[0]*L
            for j in range(T): tt[rng.randrange(L)]+=1
            p=c; B=1; E=0; th=Fraction(0)
            for h,t in zip(hh,tt):
                m=2**h*5**t
                p=m*p-1; B*=m; E=m*E+1; th+=Fraction(1,B)
                assert p==c*B-E and 0<=E<B and th==Fraction(E,B)
                affine+=1
            assert B==U*V
            values.append((p,E))
        # Generalized case: fixed multiplicative offsets (extend each chain by one factor).
        factors=[rng.choice([2,4,10,20]) for _ in starts]
        MM=math.lcm(*factors); common=MM*U*V
        Ee=[]; pp=[]
        for c,(p,E),fac in zip(starts,values,factors):
            p2=fac*p-1; e2=fac*E+1
            Ei=e2*(MM//fac)
            assert p2==Fraction(fac,MM)*(c*common-Ei)
            Ee.append(Ei); pp.append(p2)
        E0=min(Ee); delta=[x-E0 for x in Ee]
        assert min(delta)==0 and max(delta)<common
        for c,p,fac,d in zip(starts,pp,factors,delta):
            assert p==Fraction(fac,MM)*(c*common-E0-d)
            offset+=1
    cases=[]
    for r,s in [(1,1),(1,2),(2,1),(2,2),(1,3),(3,1),(2,3),(3,2),(3,3)]:
        for idx in range(2): cases.append(polycase(r,s,idx))
    # Symbolic delta-degree control (small sizes; general degree proof is in README).
    delta_deg=[]
    for r,s in [(1,1),(1,2),(2,1),(2,2)]:
        k=r+s; dd=sp.symbols('d0:'+str(k)); starts=list(range(3,3+2*k,2))
        f=3*sp.prod(c*u*v-z-d for c,d in zip(starts[:r],dd[:r]))-4*u**k-1
        g=2*sp.prod(c*u*v-z-d for c,d in zip(starts[r:],dd[r:]))-5*v**k-1
        R=sp.Poly(sp.resultant(f,g,z),u,v,*dd)
        maxuv=max(max(m[0],m[1]) for m,a in R.terms())
        maxd=max(sum(m[2:]) for m,a in R.terms())
        assert maxuv<=k*k and maxd<=k*k
        delta_deg.append([r,s,len(R.terms()),maxuv,maxd])
    # Product of local absolute values in the small-coefficient lemma.
    relchecks=0; heightchecks=0; formchecks=0
    for _ in range(1600):
        n=rng.randrange(2,7)
        pairs=rng.sample(list(product(range(4),repeat=2))[1:],n-1)+[(0,0)]
        U,V=2**rng.randrange(1,12),5**rng.randrange(1,9)
        coeff=[rng.choice([-1,1])*rng.randrange(1,300) for _ in range(n-1)]
        yy=[c*U**i*V**j for c,(i,j) in zip(coeff,pairs)]
        c0=-sum(yy)
        if c0==0: continue
        yy.append(c0); coeff.append(c0)
        g=math.gcd(*map(abs,yy)); zz=[y//g for y in yy]
        assert sum(zz)==0 and math.gcd(*map(abs,zz))==1
        Hstar=max(map(abs,zz)); A=max(map(abs,coeff))
        assert Hstar*A>=min(U,V)
        heightchecks+=1
        for i in range(n): assert strip(zz[i])<=abs(coeff[i])
        absv=[list(map(abs,zz)),[ns(x,2) for x in zz],[ns(x,5) for x in zz]]
        lhs=Fraction(1)
        for vals in absv:
            imax=max(range(n),key=lambda i:vals[i]); lhs*=math.prod(vals[:imax]+vals[imax+1:]); formchecks+=1
        assert lhs==Fraction(math.prod(map(strip,zz)),Hstar)
        assert lhs<=Fraction(A**n,Hstar)
        relchecks+=1
    # Exact expansion with positive factors and weighted first-order term zero.
    rational_controls=0
    for _ in range(800):
        r=rng.randrange(2,7); cs=rng.sample(list(range(3,70,2)),r)
        theta=Fraction(rng.randrange(0,101),101); B=2**rng.randrange(8,16)*5**rng.randrange(0,4)
        delta=[0]+[rng.randrange(0,10) for _ in range(r-1)]
        W=sum(Fraction(1,c-theta) for c in cs)
        weights=[Fraction(1,c-theta)/W for c in cs]
        x=theta-sum(w*d for w,d in zip(weights,delta))/B
        diffs=[(x-theta+Fraction(d,B))/(c-theta) for c,d in zip(cs,delta)]
        assert sum(diffs)==0 and all(t<1 for t in diffs)
        ratio=math.prod(1-t for t in diffs)
        assert ratio<=1
        assert (ratio==1)==all(t==0 for t in diffs)
        rational_controls+=1
    print(json.dumps(dict(status='AFFINE_RAY_EXACT_CONTROLS_ACCEPTED',affine_steps=affine,scaled_offsets=offset,resultants=cases,symbolic_degree_controls=delta_deg,local_product_checks=relchecks,local_form_choices=formchecks,height_checks=heightchecks,rational_stationary_controls=rational_controls),sort_keys=True,indent=2))
if __name__=='__main__': main()
