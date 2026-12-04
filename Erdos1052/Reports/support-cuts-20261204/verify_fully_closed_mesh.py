"""Verify complete finite support, dyadic equality and exact abundancy in the binary sweep."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'joint-budgets-20261204'))
from verify_joint_grid import ec_mul

data = json.loads((HERE / 'fully_closed_factors.json').read_text())
stored = {int(n): {int(p): e for p, e in f.items()} for n, f in data['factors'].items()}
certs = {int(p): c for p, c in data['primes'].items()}


@cache
def prime(p):
    if p < 2000 or (p < 10**7 and p not in certs):
        return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))
    typ, rec = certs[p]
    if typ == 'P':
        n = 1
        for q, (e, b) in rec.items():
            q = int(q)
            assert 1 < q < p and e >= 1 and prime(q)
            assert pow(b, p-1, p) == 1 and gcd(pow(b,(p-1)//q,p)-1,p) == 1
            n *= q**e
        assert n == p-1
    else:
        assert typ == 'E'
        expected = p
        for n, trace, divisor, aa, xy in rec:
            assert n == expected and n % 2 == 1 and n > 3 and trace**2 < 4*n
            order = n+1-trace
            assert divisor > 0 and order % divisor == 0
            q = order//divisor
            assert 1 < q < n and (q+1)**2 > n
            assert ((q-1)**2+n)**2 > 4*(q+1)**2*n
            x, y = xy[0]%n, xy[1]%n
            bb = (y*y-x**3-aa*x)%n
            assert gcd(4*aa**3+27*bb**2, n) == 1
            point = ec_mul(divisor,(x,y),aa,n)
            assert point is not None and ec_mul(q,point,aa,n) is None
            expected = q
        assert expected < p and prime(expected)
    return True


@cache
def factor(n):
    if n in stored:
        f = stored[n]
        assert prod(p**v for p,v in f.items()) == n
        assert all(v > 0 and prime(p) for p,v in f.items())
        return f
    assert n < 10**7
    k = n
    f = {}
    d = 2
    while d*d <= k:
        while k % d == 0:
            f[d] = f.get(d,0)+1
            k //= d
        d += 1
    if k > 1:
        f[k] = 1
    return f


def h(x):
    return (x & -x).bit_length()-1


def verify(a, rows):
    source = 2**a+1
    numerators = Counter(factor(source))
    for p,t in rows.items():
        assert p > 2 and prime(p) and t >= 1
        numerators.update(factor(p**t+1))
    assert numerators.keys() <= rows.keys() | {2}
    assert numerators[2] == a+1
    f = Fraction(source, 2**a) * prod(Fraction(p**t+1,p**t) for p,t in rows.items())
    m = sum(t>1 or factor(p+1)[2]!=1 or sum(factor(p+1).values())!=2
            for p,t in rows.items())
    return f, m, numerators[3]-rows.get(3,0)


def mesh(a):
    seen = set()
    todo = set(factor(2**a+1))-{2}
    while todo:
        p=todo.pop()
        if p not in seen:
            seen.add(p)
            todo.update(set(factor(p+1))-{2}-seen)
    H = sum(h(p+1) for p in seen)
    rows = dict.fromkeys(seen,1)
    excess = H-a-1
    for B in range(3,10000):
        if factor(B)=={B:1}:
            rows[B]=1
        for p in list(rows):
            if p <= B:
                while p**(rows[p]+1)<=2*B-1:
                    rows[p] += 1
        excess = sum(h(p**t+1) for p,t in rows.items())-a-1
        if excess>=0:
            break
    else:
        raise AssertionError('cropping error')
    # First try the asymptotic cube band, then a documented finite extension
    # to other odd high exponents with the same one-unit correction and closure.
    choices = sorted((p for p,t in rows.items() if p%8==3 and t>=3 and t%2),
                     key=lambda p:(not (rows[p]==3 and 2*B<2*p**3<3*B),-p))
    for p in choices[:excess]:
        rows[p]-=1
    # A preasymptotic fallback promotes suitable 3 mod 8 singletons whose
    # entire squared source already has its factors in the current support.
    needed=max(0,excess-len(choices))
    if needed:
        alternatives=[p for p,t in rows.items() if p<=B and p%8==3 and t==1
                      and p*p+1<10**7 and factor(p*p+1).keys()<=rows.keys()|{2}]
        assert len(alternatives)>=needed
        for p in sorted(alternatives,reverse=True)[:needed]:
            rows[p]=2
    abundance,m,surplus = verify(a,rows)
    # All finite refinements below preserve h=1 and all successor supports.
    target = Fraction(2)-Fraction(1,B)
    if abundance < target:
        for p in rows:
            t=rows[p]
            if p%4!=1 or t<2: continue
            ratio = Fraction(p**t+p,p**t+1)
            if abundance*ratio <= target:
                abundance*=ratio
                rows[p]-=1
    exact,m,surplus = verify(a,rows)
    assert exact==abundance
    scaled = ((2-exact)*10**9).__floor__()
    print('a B |U| a-H correction m floor(1e9*gap) surplus3',
          a,B,len(seen),a-H,excess,m,scaled,surplus)
    return B, rows



if __name__=='__main__':
    for n in (6,60,90,87360,146361946186458562560000):
        a=h(n)
        rows = {6:{3:1},60:{3:1,5:1},90:{3:2,5:1},
                87360:{3:1,5:1,7:1,13:1},
                146361946186458562560000:{3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}}[n]
        assert 2**a*prod(p**t for p,t in rows.items())==n
        f,m,excess=verify(a,rows)
        assert f==2 and excess==0
        print('known',n,m,'exact')
    for a in (9,27,81,243,729):
        mesh(a)
