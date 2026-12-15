"""Finite regression checks; not a proof of the universal H2 conjecture."""
from math import gcd, prod
from functools import lru_cache
from random import Random

@lru_cache(None)
def divisors(n):
    return tuple(i for i in range(1,n+1) if n%i==0)
@lru_cache(None)
def fac(n):
    f={}
    p=2
    while p*p<=n:
        while n%p==0:
            f[p]=f.get(p,0)+1
            n//=p
        p+=1
    if n>1: f[n]=1
    return f
@lru_cache(None)
def phi_even(B,l):
    # B^l+1 = product of Phi_(2d)(B) over d|l, l odd.
    return (B**l+1)//prod(phi_even(B,d) for d in divisors(l) if d<l)

pairs=one=0
for u in range(3,2500,2):
    fu=fac(u)
    for v in divisors(u)[:-1]:
        fv=fac(v)
        defect=len(divisors(u))-len(divisors(v))
        assert defect>=2**(len(fu)-1)
        assert defect>=sum(a-fv.get(q,0) for q,a in fu.items())
        for q,a in fu.items():
            b=fv.get(q,0)
            assert defect >= (a-b)*prod(t+1 for p,t in fu.items() if p!=q)
        if defect==1:
            assert len(fu)==1
            q,a=next(iter(fu.items()))
            assert v==q**(a-1)
            one+=1
        pairs+=1
print("PASS divisor-defect pairs",pairs,"equality cases",one)

gcd_checks=cyclo=0
for b,n0 in [(2,1),(5,4)]:
    B=b**n0
    for u in range(3,66,2):
        for v in divisors(u):
            factors=[phi_even(B,l) for l in divisors(u) if v%l]
            assert all(x>1 for x in factors)
            assert prod(factors)*(B**v+1)==B**u+1
            cyclo+=1
            for j in range(v,u,2*v):
                g=gcd(u,j)
                A=B**v+1
                Q=(B**u+1)//A
                Z=(B**j+1)//A
                assert gcd(Q,Z)==(B**g+1)//A
                m=n0*(u-j)
                if b==5:
                    val=lambda z:(z&-z).bit_length()-1
                    assert val(Q-Z)==1+val(m)
                gcd_checks+=1
print("PASS cyclotomic factorizations",cyclo,"quotient gcd/LTE checks",gcd_checks)

rng=Random(1052)
def tree(depth):
    kids=[tree(depth-1) for _ in range(rng.randrange(3))] if depth else []
    m=2**rng.randrange(1,4)*5**rng.randrange(3)
    p=m*prod(t[0] for t in kids)-1
    # Enforce real-label lower bound (synthetic labels need not be prime).
    if p<7: m*=5; p=m*prod(t[0] for t in kids)-1
    return p,m,kids
def shadow(t):
    p,m,kids=t
    if rng.randrange(4)==0:
        return rng.choice([-1,1]),True,True
    zs=[shadow(k) for k in kids]
    z=m*prod(x[0] for x in zs)-1
    hit=any(x[1] for x in zs)
    modal=m==2 and all(x[2] for x in zs)
    assert z%2 and z
    if hit: assert abs(z)<p
    else: assert z==p
    if abs(z)==1: assert modal
    return z,hit,modal
for _ in range(6000): shadow(tree(4))
print("PASS signed shadow shrink and modal collapse",6000)

# Construct synthetic squarefree partitions; each common factor can only
# enter a larger target. Check all prefix bounds and exact coverage.
primes=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]
checks=0
for _ in range(6000):
    ps=sorted(rng.sample(primes,rng.randint(1,len(primes))))
    z=[1]*len(ps)
    common=set()
    for i,p in enumerate(ps):
        eligible=[j for j in range(i+1,len(ps)) if z[j]*p<ps[j]]
        if eligible and rng.randrange(2):
            j=rng.choice(eligible)
            z[j]*=p
            common.add(p)
    assert ps[-1] not in common
    assert sum(x==1 for x in z)>=len(ps)-len(common)
    for k in range(1,len(ps)+1):
        assert sum(x==1 for x in z[:k])>=k-sum(p in common for p in ps[:k-1])
        assert prod(z[k:])%prod(p for p in ps[k-1:] if p in common)==0
    checks+=1
print("PASS ordered common-prime matching controls",checks)
for K in range(101):
    L0=9*2**(K+20)
    assert L0==73728*2**(K+7) and L0>=1024
print("PASS fixed-deficit cap constants",101)
print("All checks are finite controls only; no unrestricted X cap certified.")
