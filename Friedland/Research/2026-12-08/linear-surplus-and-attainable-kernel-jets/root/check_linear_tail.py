#!/usr/bin/env python3
"""Exact boundary and carry controls for LINEAR_CRITICAL_TAIL.md."""
from fractions import Fraction
from math import isqrt
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent

def ceil(x):
    return -(-x.numerator // x.denominator)

def rank_count(a, m):
    d = a + 2*m - 2
    return (a*m*m + d - 1) // d

def threshold(a, g):
    s = (a - 1)//2
    c = a*(a - 2)**2
    return s + 2*ceil(Fraction(c - g*(2*a - 3), 4*g))

def theta(a, g):
    return Fraction(a*(a - 2)**2, 2*g) - Fraction(a - 2, 2)

def cap(a):
    return 4*(2*a//5) - a

def remainder(a, m):
    s = (a - 1)//2
    h = s if (m-s)%2 == 0 else s+1
    q = (m-h)//2
    nu = 2*h-a+2
    r = rank_count(a, m)
    g = 4*(r-a*q)-a*nu
    d = a+2*m-2
    slack = r*d-a*m*m
    assert 0 <= slack < d
    assert g*d == a*(a-2)**2+4*slack
    return g, q, r, slack

counts = dict(dimensions=0, admissible_caps=0, threshold_samples=0,
              band_samples=0, equality_cases=0)
examples = []
dimensions = list(range(97, 3002, 2)) + [10001, 100001, 1000001]
for a in dimensions:
    s = (a-1)//2
    rho = s-1
    c = a*(a-2)**2
    gmax = cap(a)
    counts['dimensions'] += 1
    assert gmax > 0 and (a+gmax)%4 == 0 and 5*gmax <= 3*a
    assert 5*(gmax+4) > 3*a
    assert 2*gmax >= Fraction(6*a-32, 5)
    if 5*gmax == 3*a:
        counts['equality_cases'] += 1
        assert a-(a+gmax)//4 == gmax
    m0 = threshold(a, gmax)
    assert m0 >= a and (m0-s)%2 == 0
    bound = Fraction(5*c, 6*a-32)-Fraction(a-2, 2)+2
    simple = Fraction(5*a*a, 6)+Fraction(11*a, 18)+13
    assert m0 < bound < simple
    old_t = min((1+isqrt(4*rho-3))//2, (rho-14)//3)
    old_g = rho+old_t-(a+rho+old_t)%4
    assert gmax >= old_g and m0 <= threshold(a, old_g)

    # Every level through a=301; sampled extreme and middle levels thereafter.
    all_g = list(range((-a)%4, gmax+1, 4))
    if a > 301:
        all_g = sorted(set(all_g[:4]+all_g[-4:]+all_g[len(all_g)//2:len(all_g)//2+3]))
    for g in all_g:
        counts['admissible_caps'] += 1
        mg = threshold(a, g)
        assert (mg-s)%2 == 0 and theta(a,g) <= mg < theta(a,g)+2
        assert mg-2 < theta(a,g)
        gg, q, r, slack = remainder(a, mg)
        assert gg <= g and remainder(a, mg-2)[0] > g
        assert q > s*s
        for m in [mg, mg+2, mg+4, mg+2*a, mg+2*a*a]:
            curr, q, r, slack = remainder(a,m)
            assert curr <= g
            k=(a+curr)//4
            z=a*s*s-k*(2*a-3)
            assert q*curr-z == slack
            counts['threshold_samples'] += 1
        if g <= 2:
            continue
        last=ceil(theta(a,g-2))-1
        candidates={mg,mg+1,mg+2,last,last-1,last-2,(mg+last)//2,(mg+last)//2+1}
        for m in sorted(candidates):
            if not mg <= m <= last:
                continue
            assert m < theta(a,g-2)
            counts['band_samples'] += 1
            if (m-s)%2 == 0:
                assert remainder(a,m)[0] <= g
            else:
                src,q,r,_=remainder(a,m-1)
                dst,_,rnew,_=remainder(a,m)
                assert src == g and dst == g+2
                assert rnew-r == s+1
                k=(a+src)//4
                assert 2*r-s*(2*(m-1)-s) == 2*q+2*k-s*s > 0

    if a in [97,99,101,129,201,501,1001,10001,100001,1000001]:
        examples.append(dict(a=a,old_cap=old_g,new_cap=gmax,
                             old_threshold=threshold(a,old_g),new_threshold=m0,
                             parity=s%2,
                             first_band_inclusive_end=ceil(theta(a,gmax-2))-1))

report=dict(status='PASS',arithmetic='exact integers and fractions',counts=counts,
            examples=examples,
            scope='Finite controls of boundary formulas; uniform geometric and arithmetic proofs are in the notes.',
            formal_lean_verified=False)
(HERE/'LINEAR_TAIL_CHECKS.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
