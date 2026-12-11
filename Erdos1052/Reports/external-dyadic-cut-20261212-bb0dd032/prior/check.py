from fractions import Fraction as F
from collections import Counter
from math import prod, isqrt


def factor(n):
    out = Counter()
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] += 1
            n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        out[n] += 1
    return out


def val(n,p):
    j=0
    while n%p==0:
        j+=1; n//=p
    return j

# Exact dyadic split for integer b and rational A; tail uses the
# telescoping 1/t^2 <= 1/(t(t-1)) for t>=2.
blocks=0; tails=0; cases=0
for b in range(2,21):
    for den in range(1,8):
        for num in range(den,5*den+1):
            A=F(num,den); k=0
            while 2**k<A: k+=1
            T=2**k*b
            early=F(0)
            for i in range(k):
                u=2**i*b
                s=sum((F(1,b*t) for t in range(u,2*u)), F(0))
                assert s<=F(2,b)
                early+=s; blocks+=1
            tail=A/F(T-1)
            assert tail<=F(2,b)
            # Verify a finite telescoping tail against its exact infinite majorant.
            partial=sum((A/F(t*t) for t in range(T,T+12)),F(0))
            telescoping=A*(F(1,T-1)-F(1,T+11))
            assert partial<=telescoping<=tail
            assert early+tail<=F(2*(k+1),b)
            cases+=1; tails+=1

# CRT local density and restoration-factor tests on small prime sets.
primes=[3,5,7,11]
restores=0; crts=0
for mask in range(16):
    H={p for i,p in enumerate(primes) if mask>>i&1}
    allp=[2]+primes
    d=prod(allp)
    expected=prod(1 if p==2 or p in H else 2 for p in allp)
    actual=sum(all(x%p==0 or (p!=2 and p not in H and x%p==p-1) for p in allp) for x in range(d))
    assert actual==expected; crts+=1
    full=prod((1-F(1,p))* (1-F(1,p-1)) for p in primes)*F(1,2)
    density=prod(1-F(1 if p==2 or p in H else 2,p) for p in allp)
    assert density==full*prod(F(p-1,p-2) for p in H); restores+=1

# The five actual UPNs. No claim that they exhaust all UPNs.
known=[6,60,90,87360,146361946186458562560000]
valuation_checks=0; discard_checks=0; leaf_checks=0
# Factor the fifth number by a provided verified candidate list to avoid slow search.
for n in known:
    if n==known[-1]:
        candidates=[2,3,5,7,11,13,19,37,79,109,157,313]
        fp=Counter({q:val(n,q) for q in candidates if n%q==0})
        assert prod(q**e for q,e in fp.items())==n
        assert all(factor(q)=={q:1} for q in fp)
    else: fp=factor(n)
    assert prod(q**e+1 for q,e in fp.items())==2*n
    P={q for q,e in fp.items() if q!=2 and e==1}
    R={q for q,e in fp.items() if q!=2 and e>=2}
    leaves={p for p in P if not any((p+1)%q==0 for q in P)}
    counts=Counter(q for p in leaves for q in factor(p+1) if q!=2)
    for p in leaves:
        assert set(factor(p+1))-{2}<=R
        leaf_checks+=1
    for q,m in counts.items():
        assert m<=fp[q]; valuation_checks+=1
    for D in range(5):
        H={q for q in R if counts[q]>q**D}
        for y in range(3,41):
            discard={p for p in leaves if any((p+1)%q==0 and q not in H for q in primes if q<=y)}
            # Direct union across ALL odd factors up to y, not just small-prime control list.
            discard_all={p for p in leaves if any(q<=y and q not in H and q!=2 for q in factor(p+1))}
            upper=sum(m for q,m in counts.items() if q<=y and q not in H)
            assert len(discard)<=len(discard_all)<=upper<=y**(D+1)
            discard_checks+=1
print(dict(dyadic_cases=cases,early_blocks=blocks,tail_checks=tails,crt=crts,restoration=restores,known_upn=len(known),leaf_checks=leaf_checks,valuation_checks=valuation_checks,discard_checks=discard_checks))
