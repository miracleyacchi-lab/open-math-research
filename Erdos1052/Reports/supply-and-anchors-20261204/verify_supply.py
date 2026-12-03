"""Exact source closures, Pocklington certificates, comparable pairs and chain bounds."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'global-budget-20261204'))
import replay as previous

data = json.loads((HERE / 'supply_certificates.json').read_text())
new_factors = {int(n): {int(p): v for p,v in fac.items()} for n,fac in data['factors'].items()}
factors = previous.factors | new_factors
proofs = {int(p): {int(q): pair for q,pair in cert.items()} for p,cert in data['primes'].items()}


@cache
def prime(p):
    if p < 1000:
        return p >= 2 and all(p % d for d in range(2,isqrt(p)+1))
    if p in previous.witnesses:
        return previous.prime(p)
    assert p in proofs
    component = 1
    for q,(v,b) in proofs[p].items():
        assert 1 < q < p and v > 0 and prime(q)
        component *= q**v
        assert 1 < b < p and pow(b,p-1,p) == 1
        assert gcd(pow(b,(p-1)//q,p)-1,p) == 1
    assert (p-1) % component == 0 and component**2 > p
    return True


@cache
def closure(a,e):
    x,y = 2**a+1,5**e+1
    incoming = Counter(factors[x])
    incoming.update(factors[y])
    labels = set()
    while front := incoming.keys() - {2,5} - labels:
        for p in front:
            incoming.update(factors[p+1])
        labels.update(front)
    E = sum(incoming[p]-1 for p in labels)
    M = prod(prod(q**v for q,v in factors[p+1].items() if q not in (2,5))
             for p in factors[x] if p not in (2,5))
    return incoming[2],incoming[5],len(labels),E,M,3 in labels


def check_inequalities():
    active = 0
    horizontal = vertical = 0
    r3 = 0
    for a in range(1,33):
        for e in range(1,21):
            b2,b5,labels,excess,_,has_three = closure(a,e)
            for A in range(a,33,2*a):
                for E in range(e,21,2*e):
                    if (a,e) == (A,E):
                        continue
                    B2,B5,all_labels,extra,_,_ = closure(A,E)
                    jumps = extra-excess
                    assert jumps>=0 and B2>=b2 and B5>=b5
                    C = F(55,32) if has_three else F(11,4)
                    assert F(2)**(A-B2-a+b2)*F(5)**(E-B5-e+b5)*C > F(9,4)**jumps
                    if e == E:
                        horizontal += 1
                        assert A-B2 >= a-b2
                        if B5>b5 or jumps:
                            assert A-B2 > a-b2
                    if a == A:
                        vertical += 1
                        assert E-B5 > e-b5
                        assert F(5)**(E-B5-e+b5)>F(3,2)**(all_labels-labels)*3**jumps
                    r3 += int(has_three)
                    active += 1
    assert 3-closure(2,4)[0] == 7-closure(6,4)[0] == -4
    print('comparisons', active, 'fixed e',horizontal,'fixed a',vertical,'containing 3',r3)


def check_chain():
    cutoff = 1024
    costs = {}
    for q in reversed(range(3,cutoff+1,2)):
        if q == 5 or q%5 == 4 or any(q%d == 0 for d in range(2,isqrt(q)+1)):
            continue
        first_above = 2*q*(1+(cutoff+1)//(2*q))-1
        parents = [costs[p] for p in range(2*q-1,cutoff+1,2*q) if p in costs]
        costs[q] = F(q+1,q)*max([F(first_above+1,first_above-1)] + parents)
    leaves = [p for p in costs if (p+1)&p == 0]
    assert sorted(leaves) == [3,7,31,127]
    assert [costs[p] for p in sorted(leaves)] == [F(256,171),F(96,77),F(1024,973),F(96,95)]
    upper = F(512,511)*prod(costs[p] for p in leaves)
    assert upper == F(137438953472,69103758955) < 2
    rectangle = [2**h*5**w-1 for h in range(1,8) for w in range(4)]
    rectangle = sorted(p for p in rectangle if p >= 3 and p != 5 and all(p%d for d in range(2,isqrt(p)+1)))
    small = F(8,5)*prod(F(p+1,p-1) for p in rectangle if p!=3)
    tail = F(256,127)*(F(5,512)+F(1,500))
    assert small == F(13107200000000,4901062098933)
    assert tail == F(753,31750) and small/(1-tail)<F(11,4)
    print('zero-five chain upper', upper)


@cache
def trial(n):
    f = Counter()
    d = 2
    while d*d <= n:
        while n%d == 0:
            f[d] += 1
            n //= d
        d = d+1 if d == 2 else d+2
    if n > 1:
        f[n] += 1
    return f


@cache
def multihub(a, hubs):
    incoming = Counter(trial(2**a+1))
    bases = {p for p,e in hubs}
    for p,e in hubs:
        incoming.update(trial(p**e+1))
    labels = set()
    while front := incoming.keys() - {2} - bases - labels:
        for p in front:
            incoming.update(trial(p+1))
        labels.update(front)
    deficits = {p:e-incoming[p] for p,e in hubs}
    return a+1-incoming[2],deficits,labels,sum(incoming[p]-1 for p in labels)


def check_multihub():
    from itertools import product
    horizontal = vertical = 0
    for bases in ((),(3,),(5,),(7,),(3,5),(3,7),(5,7),(7,11),(3,5,7)):
        for exps in product((1,2),repeat=len(bases)):
            hubs = tuple(zip(bases,exps))
            for a in range(1,9):
                d,old,labels,excess = multihub(a,hubs)
                if ({3,5} & (set(bases)|labels)):
                    new = multihub(3*a,hubs)
                    assert new[0] >= d
                    horizontal += 1
                if not bases:
                    continue
                for changes in product((1,3),repeat=len(bases)):
                    if max(changes) == 1:
                        continue
                    larger = tuple((p,e*u) for (p,e),u in zip(hubs,changes))
                    _,later,new_labels,new_E = multihub(a,larger)
                    lhs = prod(F(p)**(later[p]-old[p]) for p in bases)
                    assert lhs > F(3,2)**len(new_labels-labels)*3**(new_E-excess)
                    vertical += 1
    print('multihub comparisons',horizontal,'binary',vertical,'odd prime powers')


def main():
    previous.validate()
    for p in proofs:
        assert prime(p)
    for n,fac in new_factors.items():
        assert all(v>0 and prime(p) for p,v in fac.items())
        assert prod(p**v for p,v in fac.items()) == n
    s = (5094*5**64-2)//4
    p = 4*s+1
    assert s%8 == 1 and p%8 == 5 and prime(s) and prime(p)
    assert pow(4,s,p) == p-1 and p+1 == 5094*5**64 and 5094%5
    ys,_ = previous.detached(5**43+1)
    assert p not in ys and 1+sum(previous.factors[q+1].get(5,0) for q in ys) == 11
    assert previous.passive_e(43) and 43%6==1
    for n in (s,561):
        assert n>3 and n%2 and n%5 and n%9
        a=2*n
        assert a%6 not in (3,5) and a%10 != 5 and a%14!=7
        assert all(a%(2**(r+1))!=2**r for r in range(2,33))
    print('certified',len(new_factors),'new factorizations',len(proofs),'additional prime certificates')
    check_chain()
    check_inequalities()
    check_multihub()
    indices = [n for n in range(91,250,2) if previous.admissible_s(n)]
    assert data['indices'] == indices+[561]
    for n in indices:
        B2,B5,L,_,_,_ = closure(2*n,43)
        print('grid',n,B2,B5,L)
    exps = (43,61,67,73,79)
    for e in exps:
        assert previous.passive_e(e) and e%6 == 1
        b2,b5,labels,E,M,_ = closure(1122,e)
        print('seed',e,b2,b5,labels,E)
        assert M > 10**319 * 561**2
    assert closure(1122,43)[:3] == (320,57,175)
    print('binary source s=561 has',len(factors[4**561+1])-1,'ordinary roots')
    print('M2 at 561',closure(1122,43)[4])
    print('single primitive prime root',p,'at prime s',s,'five supply >=75 at e=43')
    print('SUPPLY_AND_DIVISIBILITY_PASS')


if __name__ == '__main__':
    main()
