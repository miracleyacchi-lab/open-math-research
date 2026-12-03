"""Independent stdlib verification: integer Sylvester determinant + exact fractions.
The infinitude argument in README uses a theorem, not finite samples.
"""
import json, math, random
from fractions import Fraction as F
from itertools import product
from pathlib import Path

rng=random.Random(391052)

def poly_mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def make_poly(starts,delta,base,C,rhs):
    a=[1]
    for c,d in zip(starts,delta): a=poly_mul(a,[c*base-d,-1])
    a=[C*x for x in a]; a[0]-=rhs
    return a

def determinant(A):
    # Bareiss elimination, including exact row swaps.
    A=[row[:] for row in A]; n=len(A); sign=1; prev=1
    if n==0: return 1
    for k in range(n-1):
        if not A[k][k]:
            jj=next((j for j in range(k+1,n) if A[j][k]),None)
            if jj is None: return 0
            A[k],A[jj]=A[jj],A[k]; sign=-sign
        piv=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                z=piv*A[i][j]-A[i][k]*A[k][j]
                q,r=divmod(z,prev); assert r==0
                A[i][j]=q
            A[i][k]=0
        prev=piv
    return sign*A[-1][-1]

def resultant(f,g):
    r,s=len(f)-1,len(g)-1; n=r+s
    ff=f[::-1]; gg=g[::-1]
    rows=[]
    for i in range(s): rows.append([0]*i+ff+[0]*(n-i-len(ff)))
    for i in range(r): rows.append([0]*i+gg+[0]*(n-i-len(gg)))
    return determinant(rows)

def valuation(n,p):
    n=abs(n); assert n
    e=0
    while n%p==0: n//=p; e+=1
    return e

def strip(n): return abs(n)//(2**valuation(n,2)*5**valuation(n,5))
def padic(n,p): return F(1,p**valuation(n,p))

def main():
    raw=json.loads(Path('verification.json').read_text())
    checks=0; nonzero=0
    for case in raw['resultants']:
        r,s=case['r'],case['s']; k=r+s
        C,D,ca,ce,M=[case[x] for x in ('C','D','ca','ce','M')]
        c=case['starts']; ds=case['delta']; terms=case['coefficients']
        # Verify the nonzero coefficient on the U=0 line independently.
        leading=[(j,vv) for i,j,vv in terms if i==0]
        assert max(leading)==(k*r,(C*(-1)**r)**s*(-ce)**r)
        nonzero+=1
        def exact(U,V):
            f=make_poly(c[:r],ds[:r],M*U*V,C,ca*U**k+1)
            g=make_poly(c[r:],ds[r:],M*U*V,D,ce*V**k+1)
            return resultant(f,g)
        for U,V,val in case['probes']:
            assert sum(co*U**i*V**j for i,j,co in terms)==val==exact(U,V)
            checks+=1
        for _ in range(16):
            U,V=rng.randrange(0,13),rng.randrange(0,17)
            assert sum(co*U**i*V**j for i,j,co in terms)==exact(U,V)
            checks+=1
    planted=0
    for _ in range(300):
        r,s=rng.randrange(1,5),rng.randrange(1,5)
        k=r+s; base=rng.randrange(2,200); E=rng.randrange(0,base)
        c=rng.sample(list(range(3,80,2)),k)
        d=[0]+[rng.randrange(0,base-E) for _ in range(k-1)]
        C,D=rng.randrange(1,8),rng.randrange(1,8)
        R=C*math.prod(p*base-E-q for p,q in zip(c[:r],d[:r]))
        S=D*math.prod(p*base-E-q for p,q in zip(c[r:],d[r:]))
        f=make_poly(c[:r],d[:r],base,C,R); g=make_poly(c[r:],d[r:],base,D,S)
        assert sum(co*E**i for i,co in enumerate(f))==0
        assert sum(co*E**i for i,co in enumerate(g))==0
        assert resultant(f,g)==0
        planted+=1
    # Independent recurrence using direct summation over suffix products.
    affine=0; scaled=0
    for _ in range(800):
        k=rng.randrange(2,7); H=rng.randrange(1,15); T=rng.randrange(0,11)
        U,V=2**H,5**T; M=20
        for c in rng.sample(list(range(3,90,2)),k):
            L=rng.randrange(1,H+1); hh=[1]*L; tt=[0]*L
            for j in range(H-L): hh[rng.randrange(L)]+=1
            for j in range(T): tt[rng.randrange(L)]+=1
            mm=[2**h*5**t for h,t in zip(hh,tt)]
            Bs=[math.prod(mm[:j]) for j in range(1,L+1)]
            for j in range(1,L+1):
                E=sum(math.prod(mm[i+1:j]) for i in range(j))
                p=c*Bs[j-1]-E
                prev=c if j==1 else c*Bs[j-2]-sum(math.prod(mm[i+1:j-1]) for i in range(j-1))
                assert p==mm[j-1]*prev-1
                assert F(E,Bs[j-1])==sum(F(1,x) for x in Bs[:j])<1
                affine+=1
            assert Bs[-1]==U*V
            fac=rng.choice([1,2,4,5,10,20]); e=E*(M//fac) if fac==1 else None
            # Scale an arbitrary existing denominator by a fixed offset, using a genuine extra even multiplier when needed.
            if fac in (2,4,10,20):
                end=fac*p-1; numerator=fac*E+1
                scaledE=numerator*(M//fac)
                assert end==F(fac,M)*(c*M*U*V-scaledE)
                scaled+=1
            elif fac==1:
                assert p==F(1,M)*(c*M*U*V-E*M)
                scaled+=1
    # Arbitrary small coefficients (not necessarily zero sums): gcd-normalization height lower bound.
    heights=0
    for _ in range(5000):
        n=rng.randrange(2,8); exps=rng.sample(list(product(range(5),repeat=2)),n)
        U,V=2**rng.randrange(1,14),5**rng.randrange(1,10)
        aa=[rng.choice([-1,1])*rng.randrange(1,1000) for _ in exps]
        w=[a*U**i*V**j for a,(i,j) in zip(aa,exps)]
        g=math.gcd(*map(abs,w)); z=[x//g for x in w]
        H=max(map(abs,z)); A=max(map(abs,aa))
        assert H*A>=min(U,V)
        assert all(strip(x)<=abs(a) for x,a in zip(z,aa))
        heights+=1
    # Verify all omission patterns on an independent zero-sum vector.
    forms=0; zero_checks=0; det_checks=0
    for _ in range(800):
        n=rng.randrange(2,7); w=[rng.choice([-1,1])*rng.randrange(1,10**9) for _ in range(n-1)]
        w.append(-sum(w))
        if not w[-1]: continue
        g=math.gcd(*map(abs,w)); w=[x//g for x in w]
        H=max(map(abs,w));
        vals=[list(map(F,map(abs,w))),[padic(x,2) for x in w],[padic(x,5) for x in w]]
        om=[max(range(n),key=lambda i:row[i]) for row in vals]
        p=F(1)
        for row,j in zip(vals,om):
            p*=math.prod(x for i,x in enumerate(row) if i!=j); forms+=1
        assert p==F(math.prod(map(strip,w)),H)
        basis=[[int(i==j) for j in range(n-1)] for i in range(n-1)]+[[-1]*(n-1)]
        for j in range(n):
            assert abs(determinant([x for i,x in enumerate(basis) if i!=j]))==1
            det_checks+=1
        zero_checks+=1
    # Rational stationary case: exact elementary symmetric expansion and AM-GM gap.
    stationary=0
    for _ in range(1000):
        r=rng.randrange(2,7); c=rng.sample(list(range(3,70,2)),r)
        theta=F(rng.randrange(0,51),51); B=2**rng.randrange(8,14)*5**rng.randrange(0,3)
        delta=[0]+[rng.randrange(0,21) for _ in range(r-1)]
        A=[x-theta for x in c]; W=sum(1/x for x in A)
        x=theta-sum(F(d,1)/v for d,v in zip(delta,A))/(W*B)
        zz=[(x-theta+F(d,B))/v for d,v in zip(delta,A)]
        assert sum(zz)==0
        original=math.prod(A); new=math.prod(p-x-F(d,B) for p,d in zip(c,delta))
        assert 0<new<=original
        stationary+=1
    print(json.dumps(dict(status='INDEPENDENT_AFFINE_RAY_CONTROLS_ACCEPTED',resultant_probes=checks,nonzero_leading_checks=nonzero,planted_common_roots=planted,affine_steps=affine,scaled_offsets=scaled,small_coefficient_height_checks=heights,local_product_checks=zero_checks,local_form_choices=forms,independent_form_determinants=det_checks,rational_stationary_checks=stationary),indent=2,sort_keys=True))
if __name__=='__main__': main()
