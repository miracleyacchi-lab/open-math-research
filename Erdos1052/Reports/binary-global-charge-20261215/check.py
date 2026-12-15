from fractions import Fraction as F
from math import prod, gcd
from itertools import product
def chi(k):return 1 if k%8 in (1,7) else -1
def N(k):return 2**k-chi(k)*2**((k+1)//2)+1
def T(k):return 2**k+chi(k)*2**((k+1)//2)+1
def packet(fac, fn):
    z=F(1)
    for bits in product((0,1),repeat=len(fac)):
        k=prod(q**(j-c) for (q,j),c in zip(fac,bits))
        v=fn(k)
        z=z*v if sum(bits)%2==0 else z/v
    assert z.denominator==1
    return z.numerator
samples=[[(q,j)] for q in (17,19,23,29,31) for j in (1,2,3) if q**j<40000]
samples += [[(q,2),(p,1)] for q in (17,19,23,29) for p in (3,5,7,11,17,19) if p!=q and q*q*p<40000]
samples += [[(q,1),(p,1)] for q in (17,19,23,29,31) for p in (37,41,43,47)]
samples += [[(17,1),(19,1),(23,1)],[(19,1),(23,1),(29,1)]]
n_signed=n_odd=0
for fac in samples:
    d=prod(q**j for q,j in fac); R=prod(q for q,j in fac); c=d//R
    E=prod(q**(j-1)*(q-1) for q,j in fac); eps=(-1)**len(fac)
    nd,td=packet(fac,N),packet(fac,T)
    assert nd*td==packet(fac,lambda k:4**k+1) and gcd(nd,td)==1
    if c>=17:
        scale1=scale2=F(2**E); x=F(1,2**((c-1)//2))
    elif c==1 and min(q for q,j in fac)>=17:
        q=min(q for q,j in fac); x=F(1,2**((q-1)//2))
        scale1=F(2**(E-eps)); scale2=scale1*F(5)**eps
        assert (F(nd)/scale1>1)==(chi(q)*eps==1)
    else: continue
    Ps=(F(nd)/scale1,F(td)/scale2)
    assert min(Ps)<1<max(Ps)
    assert all(1-2*x<=P<=1/(1-2*x) and abs(P-1)<=4*x for P in Ps)
    n_signed+=1
    M=packet(fac,lambda k:2**k+1); f=F(M,2**E)
    P=f if c>=17 else f/F(3,2)**eps
    assert 1-2*x<=P<=1/(1-2*x)
    if c>=17:
        x0=F(1,2**c)
        assert (f>1)==(eps==1)
        if eps==-1: assert 1/(1-2*x0/3)<1/f<1/(1-x0)
    n_odd+=1
print('Exact signed and odd normalizations:',n_signed,n_odd)
for j in range(3,200):
    x=F(1,2**j); S=x**3/(1-x*x)
    assert (1+x)*(1-S)>1
    assert S<x*x and (1-2*x/3)*(1+x-3*x**3)>1
    if j>=9:
        assert 1/((1-5*x/8)*(1-x/3))<1+x-3*x**3
for t in range(4,301):
    b=2**t
    assert b%3==2 or b%5 in (1,4)
    if b%5==1: assert pow(2,(b+2)%10,11)==3
print('197 exact tail inequalities; 297 high-dyadic congruences')
assert F(14,10)*30**5*24*2<2*10**9
assert F(14,10)*30**6*142*4<10**12
# Exhaustive selection counts for representative factorizations. m is computed exactly.
count=0
for rank in range(1,5):
    primes=(3,5,17,19)[:rank]
    for alphas in product(range(1,5),repeat=rank):
        T0=prod(a+1 for a in alphas); Q=max(17,1+2*(T0-1).bit_length())
        A=B=0
        for exps in product(*(range(a+1) for a in alphas)):
            c=prod(q**max(j-1,0) for q,j in zip(primes,exps))
            if c>=Q:A+=1
            if any(exps) and max(exps)==1 and all(j==0 or q>=Q for q,j in zip(primes,exps)):B+=1
        assert A>=max(0,T0-(Q-1)*2**rank)
        assert B==2**sum(q>=Q for q in primes)-1
        assert A+B<=T0
        count+=1
print('Exact divisor count checks:',count)
# Denominator gap and strict exponent bound for representatives of both forms.
count=0
for W in range(0,20):
  for v in range(W-1,W+2):
   for w in (-1,0,1):
    for z in range(-3*(W+3),5):
      S=F(2)**z*F(5)**v*F(3)**w
      if not F(1,2)<S<3 or S==1:continue
      assert abs(z)<4*(W+3)
      assert S.denominator<=6*5**(W+1)
      if w==0 and S>1: assert S.denominator<=5**(W+1)
      count+=1
print('Exact rational denominator controls:',count)
print('PASS: mathematical all-size proof in PROOF.md; no actual UPN search.')
