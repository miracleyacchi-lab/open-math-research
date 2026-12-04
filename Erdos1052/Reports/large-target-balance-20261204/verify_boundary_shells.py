"""Independent exact checks for near-perfect meshes balancing small primes and the giant shell."""
from collections import Counter
from decimal import Decimal
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json

from verify_measurements import cutoff, primes_to, row_factors, strip_small

HERE = Path(__file__).resolve().parent
DATA = json.loads((HERE/'boundary_shell_certificates.json').read_text())
EXTRA_FACTORS = {int(n):{int(p):v for p,v in f.items()} for n,f in DATA['factorizations'].items()}


@cache
def certify(q):
    if q <= 10**7:
        return q >= 2 and all(q % d for d in range(2,isqrt(q)+1))
    total = 1
    for p,(e,b) in DATA['pocklington'][str(q)].items():
        p = int(p)
        assert 1<p<q and e>0 and certify(p)
        assert pow(b,q-1,q)==1 and gcd(pow(b,(q-1)//p,q)-1,q)==1
        total *= p**e
    return total==q-1


@cache
def factors(p,t):
    n = p**t+1
    if n in EXTRA_FACTORS:
        f=EXTRA_FACTORS[n]
        assert all(e>0 and certify(q) for q,e in f.items())
        assert prod(q**e for q,e in f.items())==n
        return f
    return row_factors(p,t)


def verify(case):
    a = 729
    Q = cutoff(a)
    low = {2:a}
    for p in primes_to(Q)[1:]:
        t = 1
        while p**(t+1) < 2*Q:
            t+=1
        low[p] = t
    fixed = {int(p):e for p,e in case['fixed'].items()}
    low.update(fixed)
    for p,t in case['changes']:
        assert p in low and p not in fixed and p!=2 and t>=1
        low[p]=t
    high = {}
    for step in range(50):
        rows = {**low,**high}
        received = Counter()
        for p,t in rows.items():
            received.update(factors(p,t))
        nxt = {p:v for p,v in received.items() if p>Q}
        if high==nxt:
            break
        high=nxt
    else:
        raise ValueError('finite witness failed to close')
    assert set(received)<=set(rows)
    assert max(rows.values())==a
    for p in {2, *fixed, *high}:
        assert received[p] == rows[p]+(p==2)
    n=prod(p**t for p,t in rows.items())
    sigma=prod(p**t+1 for p,t in rows.items())
    assert sigma<2*n
    common=gcd(sigma,2*n)
    u,v = sigma//common, 2*n//common
    # Independent check with no assignment of high factors to incoming rows.
    assert strip_small(u,Q)==strip_small(v,Q)==1
    assert all(u%p and v%p for p in {2,*fixed})
    gap=Fraction(2*n-sigma,n)
    gap_bounds={'2-3-5': (8289672,8289673,10**12), '2-3-5-7-11': (3790612,3790613,10**12)}
    if case['name'] in gap_bounds:
        l,r,d=gap_bounds[case['name']]
        assert Fraction(l,d)<gap<Fraction(r,d)
    m=sum(e>1 or factors(p,1).get(2)!=1 or sum(factors(p,1).values())!=2
          for p,e in rows.items() if p>2)
    nlarge2=sum(e>1 for e in high.values())
    active = sorted((p,e,received[p]) for p,e in rows.items() if received[p]!=e+(p==2))
    assert active
    print(case['name'],'n bits',n.bit_length(),'m',m,'support',len(rows),'high',len(high),
          'high repeated',nlarge2,'updates',step,'gap',format(Decimal(gap.numerator)/Decimal(gap.denominator),'.12E'),
          'first discrepancy prime,target,incoming',active[0])


if __name__=='__main__':
    for case in DATA['witnesses']:
        verify(case)

