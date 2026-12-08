"""Exact finite arithmetic regressions; not a proof of H2 or of the Subspace Theorem."""
from collections import Counter
from itertools import combinations
from math import gcd, prod, isqrt
from random import Random
import json
import sympy as sp

rng = Random(105220261208)
c = Counter()

def smooth(n):
    assert n > 0
    result = 1
    for p in (2, 5):
        while n % p == 0:
            n //= p
            result *= p
    return result

def ordinary(n):
    return n // smooth(n)

def check_groups(js, types, choices, smooth_budget):
    # js: disjoint groups of row successors, with disjoint ordinary supply.
    assert prod(map(smooth, js)) and smooth_budget % prod(map(smooth, js)) == 0
    for i, j in combinations(js, 2):
        assert gcd(ordinary(i), ordinary(j)) == 1
    numerator, denominator = [], []
    for j, t in zip(js, choices):
        g = gcd(j, types[t])
        numerator.append(j // g)
        denominator.append(types[t] // g)
        assert denominator[-1] * j == numerator[-1] * types[t]
    used = set(choices)
    for t in used:
        inds = [i for i, q in enumerate(choices) if q == t]
        lhs = prod(ordinary(js[i]) for i in inds)
        rhs = ordinary(types[t]) * prod(ordinary(numerator[i]) for i in inds)
        assert rhs % lhs == 0
        assert prod(denominator[i] for i in inds) % ordinary(types[t]) ** (len(inds) - 1) == 0
        c['type_ordinary_divisibility'] += 1
        if len(inds) > 1:
            c['repeated_type_checks'] += 1
    rhs = smooth_budget * prod(ordinary(types[t]) for t in used) * prod(numerator)
    assert rhs % prod(js) == 0
    c['group_mass_divisibility'] += 1
    c['described_groups'] += len(js)

for n in (60, 87360, 146361946186458562560000):
    fac = sp.factorint(n)
    a, e = fac.pop(2), fac.pop(5)
    assert all(v == 1 for v in fac.values())
    P = set(map(int, fac))
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P) == 2**(a+1)*5**e*prod(P)
    c['genuine_E_controls_outside_H2'] += 1
    for beta, exp in ((2,a),(5,e)):
        source = beta**exp+1
        roots = {p for p in P if source % p == 0}
        child = {p: {q for q in P if (p+1)%q==0} for p in P}
        D = set(roots)
        stack = list(roots)
        while stack:
            for q in child[stack.pop()]:
                if q not in D:
                    stack.append(q); D.add(q)
        ds = sorted(D)
        for mask in range(1 << len(ds)):
            U = {p for i,p in enumerate(ds) if (mask >> i)&1}
            if not U: continue
            A = D-U
            if any(not child[p] <= A for p in A): continue
            num, den = source*prod(p+1 for p in U), prod(U)
            assert num % den == 0
            L = num//den
            C = gcd(L, source)
            m = {p: gcd(L,p+1) for p in U}
            assert C*prod(m.values()) == L
            assert all((p+1)//m[p] == prod(child[p]&U) for p in U)
            assert smooth(L//C) == prod(smooth(p+1) for p in U)
            c['genuine_high_cuts'] += 1
            groups = [sorted(roots&U)] + [sorted(child[p]&U) for p in sorted(U)]
            groups = [g for g in groups if g]
            assert sorted(sum(groups,[])) == sorted(U)
            for group in groups:
                for p,q in combinations(group,2):
                    G=p*q; J=(p+1)*(q+1); S=J-G-1; W=S*S-4*G
                    assert S==p+q and isqrt(W)==abs(p-q)
                    assert sorted(((S-isqrt(W))//2,(S+isqrt(W))//2))==[p,q]
                    c['genuine_sibling_pair_recoveries'] += 1
            for _ in range(10):
                # Partition into disjoint arbitrary groups, not just sibling groups.
                v = sorted(U); rng.shuffle(v); js=[]
                while v:
                    k=rng.randint(1,min(3,len(v)))
                    js.append(prod(p+1 for p in v[:k])); v=v[k:]
                types = [prod(rng.sample(js,rng.randint(1,len(js))))*rng.randint(1,25) for _ in range(3)]
                check_groups(js,types,[rng.randrange(3) for _ in js],smooth(L//C))
                c['genuine_group_partitions'] += 1

primes = list(sp.primerange(7,2500))
for _ in range(1500):
    q = rng.sample(primes, rng.randint(1,25))
    js=[]
    while q:
        k=rng.randint(1,min(4,len(q)))
        js.append(2**rng.randrange(1,12)*5**rng.randrange(0,8)*prod(q[:k])); q=q[k:]
    types=[prod(rng.sample(js,rng.randint(1,len(js))))*rng.randint(1,50) for _ in range(rng.randint(1,5))]
    check_groups(js,types,[rng.randrange(len(types)) for _ in js],prod(map(smooth,js)))
    c['synthetic_unique_supply_controls']+=1
# Necessity of the disjoint ordinary-supply condition.
assert 14*14 > smooth(14*14)*ordinary(14)
c['overlap_negative_controls'] += 1

X=sp.Symbol('X')
for _ in range(100):
    # Fixed polynomial pairs for the exact symmetric reconstruction arithmetic.
    f=sp.Poly(rng.randint(1,10)*X**rng.randint(1,4)+rng.randint(1,10), X)
    h=sp.Poly(rng.randint(1,10)*X**rng.randint(1,4)+rng.randint(1,10), X)
    G=f*h; J=(f+1)*(h+1); S=J-G-1
    assert S==f+h and S*S-4*G==(f-h)**2
    c['polynomial_pair_identities']+=1
    # Fixed value-gcd lifting, rational polynomial quotient.
    A=G.as_expr(); B=(f*(h+1)).as_expr(); H=sp.gcd(A,B)
    A0=sp.cancel(A/H); B0=sp.cancel(B/H)
    R=int(sp.resultant(A0,B0,X))
    assert R!=0
    z=2**rng.randint(3,10)
    av,bv,hv=[int(t.subs(X,z)) for t in (A,B,H)]
    d=gcd(av,bv)//abs(hv)
    assert gcd(av,bv)==abs(hv)*d and abs(R)%d==0
    c['polynomial_value_gcd_controls']+=1
print(json.dumps(dict(sorted(c.items())),indent=2,sort_keys=True))
