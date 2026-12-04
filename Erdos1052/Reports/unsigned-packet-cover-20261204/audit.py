from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import prod
import json, random

rng=random.Random(1052)
counts={}
def hit(k): counts[k]=counts.get(k,0)+1

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]
def mu(n):
    s=1; p=2
    while p*p<=n:
        if n%p==0:
            n//=p; s=-s
            if n%p==0: return 0
        p+=1
    return -s if n>1 else s
@lru_cache(None)
def cyclo(m,d):
    n=2**(m*d)+1
    for c in divisors(d)[:-1]:
        q=cyclo(m,c); assert n%q==0; n//=q
    return n
for m in range(7,33):
    x=F(1,2**m); S=x**3/(1-x*x)
    assert (1+x)/(1-S)<F(320,313)
    assert (1+x)*(1-S)>1
    assert (1-S)/(1+x)>1-x
    assert 1/((1+x)*(1-S))<1-x+2*x*x<1-F(2,3)*x
    D=(1-x/2)*(1-x/(4*(2-x)))*(1-x/3)
    assert D-(1-x+2*x*x)==x*(1-43*x)/24>0
    hit('rational_envelope')
    for R in [1,3,5,7,11,15,21,33,35,55,77,105]:
        ds=divisors(R); phi=sum(mu(R//d)*d for d in ds)
        f=F(cyclo(m,R),2**(m*phi))
        g=prod((1+x**d)**mu(R//d) for d in ds)
        assert f==g
        assert (1<f<F(320,313)) if mu(R)==1 else (1-x<f<1-x+2*x*x)
        hit('mobius_vs_recursive')
        if m%2==0:
            p=2**(m+1)-1; p1=8*p-1
            assert F(p+1,p)*F(p1+1,p1-1)/(1-x/3)==1/D
            hit('path_bound')

def forced(k, qs, es):
    # Sufficient conditions ONLY; no primality assumption on synthetic roots.
    m3=pow(2,k,3); m5=pow(2,k,5); m10=pow(2,k,10)
    for q,i in zip(qs,es):
        t=max(i-1,0)
        m3=m3*pow(q,t,3)%3; m5=m5*pow(q,t,5)%5; m10=m10*pow(q,t,10)%10
    active=[(q,i) for q,i in zip(qs,es) if i]
    return (not active or m3==2 or m5==4 or m10==6 or
            (len(active)==1 and active[0][0]==3))
for k in range(3,81):
    assert forced(k,[],[])
    for q in [3,5,7,11,13,17,19,23,29,31,37,41,43,47,101,103,107,109]:
        c=0
        for i in range(1,81):
            c+=forced(k,[q],[i])
            assert c>=(i+3)//4
            if q==3: assert c==i
            if q==5 and k%2==0: assert c*2>=i
            hit('prime_power_prefix')
    # h=b+1 or its first mandatory parent has a fixed small divisor.
    b=2**k
    assert (b+1)%3==0 or (b+1)%5==0 or (pow(2,b+2,11)-3)%11==0
    hit('squarefree_base')

def residue_counts(qs,js,mod):
    v=[0]*mod; v[1]=1
    for q,j in zip(qs,js):
        w=[0]*mod
        for r,c in enumerate(v):
            for i in range(j+1): w[r*pow(q,max(i-1,0),mod)%mod]+=c
        v=w
    return v
for _ in range(1600):
    qs=rng.sample([7,11,13,17,19,23,29,31,37,41],rng.randrange(0,6))
    js=[rng.randrange(1,6) for q in qs]; t=prod(j+1 for j in js)
    for mod,C in [(3,2),(5,64)]:
        v=residue_counts(qs,js,mod)
        brute=[0]*mod
        for es in product(*(range(j+1) for j in js)):
            brute[prod(pow(q,max(i-1,0),mod) for q,i in zip(qs,es))%mod]+=1
        assert v==brute and C*v[1]>=t
        hit('group_distribution')
for _ in range(1200):
    k=rng.randrange(3,70)
    qs=rng.sample([3,5,7,11,13,17,19,23],rng.randrange(0,6))
    js=[rng.randrange(1,6) for q in qs]; t=prod(j+1 for j in js)
    c=sum(forced(k,qs,es) for es in product(*(range(j+1) for j in js)))
    r=len(qs); assert c>=2**r+sum((j+3)//4-1 for j in js)
    assert sum(js)<=4*(c-2**r+r)
    if k%2: assert t<=c*(c+1)
    else: assert t<=32*c*(2*c+1)
    hit('all_divisor_profiles')
# Q3: check exact binary chain algebra and forced compositeness.
for n in range(8,161,2):
    p=2**(n+1)-1; Q=2**(2*n)-2**n+1
    for j in range(n):
        assert p==1+2**(j+1)*(2**n-1)
        if j<n-1: p=2*p-1
    assert p==Q
    if n==8: assert (2**(n+1)-1)%7==0
    elif n%5==0:
        v=2**(n//5); d=v*v-v+1
        assert 1<d<Q and Q%d==0
    else:
        js=[j for j in range(10) if (1+pow(2,j+1,11)*(pow(2,n,11)-1))%11==0]
        assert len(js)==1 and js[0]<n
    hit('triple_layer_obstruction')
# Independently check the forced all-ones chain from the binary expansion.
for n in range(2,15):
    target=2**n-1
    for mask in range(1<<(n-2)):
        suffix=[0]+[i for i in range(1,n-1) if mask>>(i-1)&1]+[n-1]
        assert (sum(2**i for i in suffix)==target)==(len(suffix)==n)
        hit('binary_chain_uniqueness')
# Odd-a grouping; small exact cyclotomic products and disjoint divisor partition.
for q in [7,11,13]:
    for v in [1,3,5,9,15]:
        for d in divisors(v):
            assert cyclo(1,d)*cyclo(1,d*q)==cyclo(q,d)
            hit('odd_base_pair_identity')
        for j in range(1,7):
            groups=[(d,d*q) for d in divisors(v)]+[(d*q**i,) for d in divisors(v) for i in range(2,j+1)]
            assert sorted(x for g in groups for x in g)==sorted(d*q**i for d in divisors(v) for i in range(j+1))
            assert 2*len(groups)>=(j+1)*len(divisors(v))
            hit('odd_base_pair_partition')
print(json.dumps({'status':'PASS','scope':'exact arithmetic regressions, not actual H2 witnesses or Lean checks','counts':counts,'total':sum(counts.values())},indent=2,sort_keys=True))
