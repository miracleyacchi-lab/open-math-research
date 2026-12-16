from itertools import combinations, product
from math import prod, gcd, lcm, isqrt
from fractions import Fraction
from random import Random

P=[7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151]
# Verify all residue classes mod25 exactly.
R=(3,7,11,19)
M=tuple(m for m in range(1,20,2) if gcd(m,20)==1)
table=[]
for m in M:
    t=[]
    for q in R:
        row=[]
        for r in R:
            N=((1+pow(2,m,25))*(1+pow(2,m*q*r,25))+(1+pow(2,m*q,25))*(1+pow(2,m*r,25)))%25
            assert (N==0)==({q,r}=={11,19})
            row.append(N)
        t.append(row)
    if m==1: table=t
print('exhaustive mod25 classes:', len(M)*len(R)**2, 'm=1 table:',table)

# All-size identity checked at selected synthetic index shapes without factoring Q_d.
def packet_mod(qs,m,n):
    value=1
    for b in product((0,1),repeat=len(qs)):
        z=prod(q for q,x in zip(qs,b) if x)
        a=(1+pow(2,m*z,n))%n
        assert gcd(a,n)==1
        value=value*(a if (len(qs)-sum(b))%2==0 else pow(a,-1,n))%n
    return value
cnt=0
for k in range(1,5):
    for qs in combinations(P,k):
        for m in (1,qs[0],qs[-1]**2):
            assert packet_mod(qs,m,8)==(3 if m==1 else 1)
            r=packet_mod(qs,m,5)
            if any(q%4==1 for q in qs) or k>=3: assert r==1
            elif k==2: assert r==4
            else: assert r in (2,3)
            if len(qs)==2 and all(q%4==3 for q in qs):
                assert (packet_mod(qs,m,25)==24)==({q%20 for q in qs}=={11,19})
            cnt+=1
print('synthetic modular packet checks:',cnt)

# Exact sqrt lower bound by integer interval arithmetic for all sampled bins.
rng=Random(1052)
c=0
S=10**8
for _ in range(5000):
    qs=rng.sample(P,rng.randrange(1,len(P)+1))
    bins=[[] for _ in qs]
    for q in qs: bins[rng.randrange(len(bins))].append(q)
    for b in bins:
        if len(b)>=2:
            assert isqrt(prod(b)*S*S)>=sum(isqrt(q*S*S)+1 for q in b)
            c+=1
print('packing bin regressions:',c)
# Exact harmonic weighted Cauchy checks with integer lower bounds for radicals.
c=0
for _ in range(3000):
    A=rng.randrange(4,35); n=rng.randrange(1,8)
    delta=[rng.randrange(1,5) for i in range(n)]
    k=[A*n*d+rng.randrange(1,100) for d in delta]
    H=[2*rng.randrange(1,1000) for i in range(n)]
    assert sum(Fraction(d,ki) for d,ki in zip(delta,k))<Fraction(1,A)
    assert sum(ki*h for ki,h in zip(k,H))*S*S>A*sum(isqrt(d*h*S*S) for d,h in zip(delta,H))**2
    c+=1
print('harmonic packing regressions:',c)
# Exact LTE and combined packet/5-resonance divisibility.
def val(n,p):
    s=0
    while n%p==0:
        n//=p;s+=1
    return s
c=0
for H in range(1,2001):
    z=val(2**H-1,5)
    assert (z>0)==(H%4==0)
    if z:
        assert z==1+val(H//4,5) and 4*z<=H and H%(4*5**(z-1))==0
        for d in P:
            if H%(2*d)==0:
                assert H%(4*d*5**(z-1))==0
                c+=1
print('5-adic tests:',2000,'combined packet payments:',c)
# Factor degree dominance for any g0|qr and any tested positive t multiple of g0.
c=0
for q,r in combinations(P,2):
    for g in (1,q,r,q*r):
        phi=prod(x-1 for x in (q,r) if g%x==0)
        for z in range(1,20):
            t=g*z
            assert Fraction(t*phi,g)>Fraction(t+1,4)
            c+=1
print('degree dominance controls:',c)
print('PASS (finite regressions and exhaustive small residue table, not UPN witnesses)')
