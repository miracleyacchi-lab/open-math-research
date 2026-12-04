"""Exact squarefree-odd near-perfect controls, with recursive prime certificates."""
from collections import Counter
from fractions import Fraction
from functools import cache
import json
from math import gcd, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = json.loads((HERE/'squarefree_near_witnesses.json').read_text())
SMALL = (3,5,7,11,13,17,19,23,29,31)
BASE = {3:1,5:1,7:1,13:1}
KNOWN = (6,60,90,87360,146361946186458562560000)


def trial(n):
    f = {}
    p = 2
    while p*p <= n:
        while n%p == 0:
            f[p] = f.get(p,0)+1
            n //= p
        p += 1
    if n>1:
        f[n] = 1
    return f


def valuation(n,p):
    count = 0
    while n%p == 0:
        count += 1
        n //= p
    return count


@cache
def prime(p):
    if p<100:
        return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
    g, factors = DATA['pratt'][str(p)]
    assert prod(q**v for q,v in factors)==p-1
    assert len({q for q,v in factors})==len(factors)
    assert all(v>0 and 1<q<p and prime(q) for q,v in factors)
    assert pow(g,p-1,p)==1
    assert all(gcd(pow(g,(p-1)//q,p)-1,p)==1 for q,v in factors)
    # Every prime divisor supports order p-1 by the preceding congruences.
    return True


def singleton_arrivals(odd, succ):
    c = Counter()
    for p,t in odd.items():
        if t==1:
            c.update({r:v for r,v in succ[p].items() if r!=2})
    j = sorted({r for r,v in c.items() if v>odd.get(r,0)} |
               {p for p,t in odd.items() if t>1})
    return c,j


def verify_known():
    expected = ([],[],[3],[],[5])
    for n,j0 in zip(KNOWN,expected):
        f = trial(n)
        assert prod(p**t+1 for p,t in f.items())==2*n
        a = f.pop(2)
        succ = {p:trial(p+1) for p,t in f.items() if t==1}
        c,j = singleton_arrivals(f,succ)
        assert j==j0 and all(v<=f[r] for r,v in c.items())
        for r in set(f)|set(SMALL):
            assert valuation(2**a+1,r)+sum(valuation(p**t+1,r) for p,t in f.items())==f.get(r,0)
        print('known',n,'J',j,'C',dict(sorted(c.items())))


def verify_witness(j, vals, successor):
    a = 6+2*j
    assert len(vals)==len(set(vals))==j
    assert all(p>31 and p%8==3 and prime(p) for p in vals)
    odd = BASE|{p:1 for p in vals}
    succ = {p:trial(p+1) for p in BASE}
    for p in vals:
        f = {int(r):v for r,v in successor[str(p)].items()}
        assert prod(r**v for r,v in f.items())==p+1
        assert all(v>0 and prime(r) for r,v in f.items())
        assert all(r not in f for r in SMALL)
        succ[p] = f
    c,bad = singleton_arrivals(odd,succ)
    assert bad and bad[0]>31
    assert all(c[r]+valuation(2**a+1,r)==odd.get(r,0) for r in SMALL)
    assert all(valuation(2**a+1,r)==valuation(65,r) for r in SMALL)
    assert sum(f.get(2,0) for f in succ.values())==a+1
    # 3 and 7 are the anchors in the old odd support; the new half-shifts are even >2.
    assert {p for p in BASE if not prime((p+1)//2) or (p+1)//2==2}=={3,7}
    ratio = Fraction((2**a+1)*prod(p+1 for p in odd), 2**a*prod(odd))
    deficit = 2-ratio
    assert Fraction(49,10**15)<deficit<Fraction(50,10**15)
    sources = [p for p in odd if (p+1)%bad[0]==0]
    print('j a m first_J C target suppliers deficit scaled floor (10^-18)',
          j,a,j+2,bad[0],c[bad[0]],odd.get(bad[0],0),sources,
          (10**18*deficit).__floor__())


if __name__=='__main__':
    verify_known()
    for j, (vals,succ) in sorted(DATA['roots'].items(),key=lambda item:int(item[0])):
        verify_witness(int(j),vals,succ)
    for p in DATA['pratt']:
        assert prime(int(p))
    print(len(DATA['pratt']),'recursive prime certificates passed')
