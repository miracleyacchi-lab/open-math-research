"""Finite exact regressions for root-disk and residual budget lemmas.
Synthetic integer trees are not asserted to have prime labels.
"""
import json, random, math
from collections import Counter
from functools import lru_cache
from fractions import Fraction
import sympy as sp
Z=sp.Symbol('Z')

def poly_mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return r

def tree_rows(t):
    yield t
    for c in t[3]:yield from tree_rows(c)

def encode(t,b,L,marks):
    label,h,w,ch=t
    j=marks.get(id(t),0); delta=h-j*L
    P=[0]*j+[b**max(0,delta)*(7-b)**w]
    E=max(0,-delta); d=j; pos=max(0,delta); neg=E; W=w; R=(-delta+j-1)//j if j and delta<0 else 0
    for c in ch:
        v=encode(c,b,L,marks);P=poly_mul(P,v[0]);E+=v[1];d+=v[2];pos+=v[3];neg+=v[4];W+=v[5];R=max(R,v[6])
    P[0]-=b**E
    return P,E,d,pos,neg,W,R

def eval_int(P,x):
    z=0
    for a in reversed(P):z=z*x+a
    return z

def eval_gauss(P,x,y):
    a=c=0
    for k in reversed(P):a,c=a*x-c*y+k,a*y+c*x
    return a,c

def synthetic(b,rng,depth=0):
    h=rng.randint(0,10);w=rng.randint(0,4)
    if b==2 and not h:h=1
    if b==5 and not w:w=1
    ch=tuple(synthetic(b,rng,depth+1) for _ in range(rng.randrange(3) if depth<3 else 0))
    p=b**h*(7-b)**w*math.prod(c[0] for c in ch)-1
    return p,h,w,ch

@lru_cache(None)
def factor(n):
    return tuple((int(p),int(v)) for p,v in sorted(sp.factorint(n).items()))

def actual_tree(p,b):
    seen=set()
    def rec(q):
        if q in seen:raise ValueError('collision')
        seen.add(q);fs=dict(factor(q+1))
        if any(v!=1 for r,v in fs.items() if r not in (2,5)):raise ValueError('ordinary square')
        return q,fs.get(b,0),fs.get(7-b,0),tuple(rec(r) for r in fs if r not in (2,5))
    try:t=rec(p)
    except ValueError:return None
    F=math.prod((Fraction(q+1,q) for q in seen),start=Fraction(1))
    return (t,F) if F<2 else None

cnt=Counter();rng=random.Random(1052); fixtures=[]

def check_encoding(t,b,L,marks):
    P,E,d,pos,neg,W,R=encode(t,b,L,marks)
    p=t[0]; gamma=7-b
    assert E==neg and len(P)-1==d and P[-1]>0
    assert eval_int(P,b**L)==b**E*p
    assert P[-1]<=b**pos*gamma**W
    cnt['encodings']+=1;cnt['leading_coefficients']+=1
    radius=b**(R+1)
    # exact Gaussian integer samples on and outside the proven disk.
    for x,y in [(radius,0),(0,radius),(-radius,0),(radius,radius),(radius+1,2),(2,radius+2)]:
        a,c=eval_gauss(P,x,y)
        assert a*a+c*c>=b**(2*E)
        cnt['disk_samples']+=1
    if d:
        # positive-root existence via a deepest marked subtree.
        def has(v):return marks.get(id(v),0)>0 or any(has(c) for c in v[3])
        v=t
        while any(has(c) for c in v[3]):v=next(c for c in v[3] if has(c))
        Q,E0,*_=encode(v,b,L,marks)
        assert Q[0]<0 and eval_int(Q,b**L)>0
        cnt['deepest_positive_root_brackets']+=1
    return P,E,d,pos,neg,W,R

for _ in range(450):
    b=rng.choice((2,5));t=synthetic(b,rng);L=rng.randint(1,8);vs=list(tree_rows(t));
    for mode in ('floor','signed'):
        marks={id(v):v[1]//L if mode=='floor' else rng.randint(0,(v[1]+L-1)//L+1) for v in vs}
        P,E,d,pos,neg,W,R=check_encoding(t,b,L,marks)
        B=pos+neg+W
        # one-sided conversion with enhanced cost B+dR (when R>=L use j=0;
        # synthetic signed marks can have R>L if L small only if h<0, impossible).
        if d:
            assert R<=L
            L0=L-R
            if L0>=1:
                offsets=[v[1]-marks[id(v)]*L0 for v in vs]
                assert min(offsets)>=0
                cost=sum(offsets)+W
            else:cost=sum(v[1]+v[2] for v in vs)
            assert cost<=B+d*R
            cnt['one_sided_conversions']+=1
    cnt['synthetic_trees']+=1

# Evaluate source primes in small genuine local closures. The extra large
# witnesses are checked by modular exponentiation and exact resultants when small.
inputs=[]
for b,limit in [(2,24),(5,14)]:
    for n in range(1,limit+1):
        for p,e in factor(b**n+1):
            if p not in (2,5):inputs.append((b,n,p))
inputs += [(2,8190,16381),(2,524286,1048573),(5,12715657552,305175781249)]
for b,n,p in inputs:
    tF=actual_tree(p,b)
    if tF is None:continue
    t,F=tF;vs=list(tree_rows(t));gamma=7-b
    assert pow(b,n,p)==p-1
    cnt['local_root_occurrences']+=1
    H=sum(v[1] for v in vs);W0=sum(v[2] for v in vs)
    assert p*F==b**H*gamma**W0
    for L in range(1,min(10,max(v[1] for v in vs)+3)+1):
        for mode in ('floor','nearest'):
            marks={id(v):v[1]//L if mode=='floor' else (2*v[1]+L)//(2*L) for v in vs}
            P,E,d,pos,neg,W,R=check_encoding(t,b,L,marks)
            cnt['actual_representations']+=1
            if not d:continue
            # General signed formula, only in the large scale branch.
            if L>=E+2:
                assert R<=E
                q=(2*n+L)//(2*L);r=n-q*L
                assert 2*abs(r)<=L
                # Test inequalities without floating-point logs.
                # d L^2 < 2n[d(R+1)+A] + [d(R+5)+2E]L
                ell=d*L*L-2*n*d*(R+1)-(d*(R+5)+2*E)*L
                if ell>0:assert b**ell < (b**pos*gamma**W)**(2*n)
                cnt['signed_scale_inequalities']+=1
                pp=sp.Poly(sum(c*Z**i for i,c in enumerate(P)),Z,domain=sp.ZZ)
                cont,prim=pp.primitive();assert int(cont)>0 and prim.is_irreducible
                assert int(prim.eval(b**L))%p==0
                cnt['irreducible_large_scale']+=1
                if q<=128:
                    T=sp.Poly(b**max(r,0)*Z**q+b**max(-r,0),Z,domain=sp.ZZ)
                    res=int(sp.resultant(prim,T));assert res and res%p==0
                    assert abs(res)<=int(prim.LC())**q*2**d*b**(d*(q*(R+1)+abs(r)))
                    cnt['exact_resultants']+=1
                else:cnt['resultants_skipped_large_degree']+=1
            if mode=='floor' and L>=2:
                assert E==R==0
                ell=d*(L*L-5*L-2*n)
                if ell>0:assert b**ell<(b**pos*gamma**W)**(2*n)
                cnt['one_sided_scale_inequalities']+=1
                # exact mass/height envelope with A <= kappa B.
                B=pos+W;kap=3 if b==2 else 1
                v0=5*d+kap*B
                z=2*n*d*(d+kap*B);v0+=math.isqrt(z)+(math.isqrt(z)**2<z)
                assert p.bit_length()<=v0 or p<=b**v0
                assert H<=v0
                cnt['mass_height_envelopes']+=1
                if n>1000 and len(fixtures)<12:fixtures.append(dict(b=b,n=n,p=p,L=L,d=d,B=B,upper=v0))

# Exhaustive small coordinate subsets: mixed leaf pairs with second coordinate
# bounded by B, first coordinate sum H. M^2<=2BH.
from itertools import combinations
pairs=[(h,w) for h in range(1,5) for w in range(1,5)]
for mask in range(1<<len(pairs)):
    selected=[v for i,v in enumerate(pairs) if mask>>i&1]
    H=sum(h for h,w in selected);B=max((w for h,w in selected),default=0);M=len(selected)
    assert M*M<=2*B*H
    cnt['mixed_leaf_packing']+=1

# Exact integer envelopes for the aggregate proof. In the actual asymptotic
# proof B0=floor(log2(n)/(2048D)), eventually B0>=D and nD>=10000B0.
for _ in range(5000):
    D=rng.randint(1,1000);B=rng.randint(D,D+10000);n=10000*B//D+1+rng.randint(0,100000)
    s=2*n*D*(D+3*B);V=5*D+3*B+math.isqrt(s)+(math.isqrt(s)**2<s)
    assert V*V<=9*n*D*B
    cnt['low_mass_envelope_profiles']+=1
print(json.dumps({'counts':dict(sorted(cnt.items())),'large_local_fixtures':fixtures},sort_keys=True,indent=2))
