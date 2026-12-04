"""Replay certified source factors and the rational Pareto boundaries, using Python 3."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'supply-and-anchors-20261204'))
import verify_supply as prior

data = json.loads(gzip.decompress((HERE/'joint_certificates.json.gz').read_bytes()))
new_factors = {int(n): {int(q):v for q,v in f.items()} for n,f in data['factors'].items()}
factors = prior.factors | new_factors
pocklington = {int(n):f for n,f in data['P'].items()}
elliptic = {int(n):f for n,f in data['E'].items()}


def ec_add(P,Q,a,n):
    if P is None or Q is None:
        return Q if P is None else P
    x,y = P
    u,v = Q
    if x == u:
        if (y+v) % n == 0:
            return None
        assert y == v
        slope = (3*x*x+a)*pow(2*y,-1,n) % n
    else:
        slope = (v-y)*pow(u-x,-1,n) % n
    X = (slope*slope-x-u) % n
    return X,(slope*(x-X)-y) % n


def ec_mul(k,P,a,n):
    R = None
    while k:
        if k & 1:
            R = ec_add(R,P,a,n)
        k //= 2
        if k:
            P = ec_add(P,P,a,n)
    return R


@cache
def prime(n):
    if n < 2000:
        return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))
    if n in prior.proofs or n in prior.previous.witnesses:
        return prior.prime(n)
    if n in pocklington:
        component = 1
        for key,(v,w) in pocklington[n].items():
            q = int(key)
            assert 1<q<n and v>0 and prime(q)
            component *= q**v
            assert 1<w<n and pow(w,n-1,n)==1 and gcd(pow(w,(n-1)//q,n)-1,n)==1
        assert (n-1) % component == 0 and component**2>n
        return True
    expected = n
    for N,t,s,a,P in elliptic[n]:
        assert N == expected and N % 2 == 1 and N > 3 and t*t < 4*N
        m = N+1-t
        assert s>0 and m % s == 0
        q = m//s
        assert 1<q<N and (q+1)**2>N and ((q-1)**2+N)**2 > 4*(q+1)**2*N
        x,y = P[0]%N,P[1]%N
        b = (y*y-x**3-a*x) % N
        assert gcd(4*a**3+27*b*b,N) == 1
        Q = ec_mul(s,(x,y),a,N)
        assert Q is not None and ec_mul(q,Q,a,N) is None
        expected = q
    assert expected<n and expected.bit_length()<=64 and prime(expected)
    return True


def test_certificates():
    prior.previous.validate()
    for n in prior.proofs:
        assert prior.prime(n)
    for store,checker in ((prior.new_factors,prior.prime),(new_factors,prime)):
        for n,f in store.items():
            assert all(v>0 and checker(q) for q,v in f.items())
            assert prod(q**v for q,v in f.items()) == n
    for p in elliptic.keys()|pocklington.keys():
        assert prime(p)


def allowed_binary(a):
    r = (a&-a).bit_length()-1
    return a%6 not in (3,5) and a%10!=5 and a%14!=7 and r not in (
        2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32)


def allowed_five(e):
    return prior.previous.passive_e(e) and e%8!=0 and (not e%2 or e%6==1)


def odd_branch(a):
    return a%4==2 and a//2>3 and prior.previous.admissible_s(a//2)


@cache
def forest(b,n):
    fac = factors[b**n+1]
    pending = set(fac)-{2,5}
    labels = set()
    while pending:
        p = pending.pop()
        if p not in labels:
            labels.add(p)
            pending |= factors[p+1].keys()-{2,5}-labels
    return frozenset(labels)


def row(a,e):
    U = forest(2,a) | forest(5,e)
    f2 = factors[2**a+1]
    f5 = factors[5**e+1]
    b2 = f2.get(2,0)+f5.get(2,0)+sum(factors[p+1].get(2,0) for p in U)
    b5 = f2.get(5,0)+f5.get(5,0)+sum(factors[p+1].get(5,0) for p in U)
    return (Fraction(b5,e),Fraction(b2,a+1),a,e,b2,b5)


def right_frontier(rows):
    # A point is dominated when a different ratio pair is >= in both coordinates.
    by_x = {}
    for r in rows:
        by_x.setdefault(r[0],[]).append(r)
    high_y = -1
    kept = []
    for x in sorted(by_x,reverse=True):
        y = max(r[1] for r in by_x[x])
        if y>high_y:
            kept.extend(sorted(r for r in by_x[x] if r[1]==y))
            high_y = y
    return kept


def summarize(tag,rows):
    hits = [r for r in rows if r[0]>=1]
    top = max(hits,key=lambda r:r[1]) if hits else None
    frontier = right_frontier(rows)
    # Independent dominance test for frontiers and cover, including coincident ratios.
    assert all(not any(t[0]>=r[0] and t[1]>=r[1] and t[:2]!=r[:2] for t in rows) for r in frontier)
    assert all(any(t[0]>=r[0] and t[1]>=r[1] for t in frontier) for r in rows)
    assert all(r[0]<1 or r[1]<1 for r in rows)
    print(tag,len(rows),'hits',len(hits),'B5 equal',sum(r[0]==1 for r in hits),
          'highest B2 ratio on hits',None if top is None else (top[2:],str(top[1])))
    print('hit frontier',[(r[2],r[3],r[4],r[5]) for r in frontier if r[0]>=1])
    return frontier


def progression_check():
    old = forest(2,787)|forest(5,46)
    new = forest(2,151)-old
    inc = Counter(factors[2**151+1])
    inc[3] -= 1
    for p in new:
        inc.update(factors[p+1])
    exponent = sum(v for p,v in inc.items() if p not in (2,5))-len(new)
    old_factor = prod(p**(v-(p in new)) for p,v in inc.items() if p not in (2,5))
    assert (len(new),inc[5],exponent,old_factor)==(19,14,25,2368636528707116386986267)
    lower = Fraction(32,55)*5**14*old_factor*Fraction(3,4)**25
    assert 2**102<lower<2**103
    assert row(787,46)[4:]==(265,46)


def check_strictness():
    covered = 0
    binary = sorted({a for a in range(1,2001) if 2**a+1 in factors})
    for a in binary:
        for r in (3,5,7,11,13,17,19):
            if r*a not in binary:
                continue
            for e in (1,4,43,46):
                try:
                    b = row(a,e)[4]
                    B = row(r*a,e)[4]
                except KeyError:
                    # The factor database includes incidental source divisors whose
                    # own full ordinary closure need not have been certified.
                    continue
                u = a
                while u%2==0:
                    u//=2
                while u%r==0:
                    u//=r
                change = (r*a-B)-(a-b)
                if u>r or (r==3 and a!=2):
                    assert change>=1
                if a==2 and r==3:
                    U = forest(2,a)|forest(5,e)
                    assert change==3*(7 in U)+(13 in U)
                covered += 1
    all_odd_comparisons = 0
    for a in binary:
        for A in binary:
            if A<=a or A%a or (A//a)%2==0:
                continue
            for e in (1,4,43,46):
                try:
                    change=(A-row(A,e)[4])-(a-row(a,e)[4])
                except KeyError:
                    continue
                assert change>=0
                if a%2:
                    assert change>0
                elif not change and a>=3:
                    leaf = 2**(a+1)-1
                    assert leaf in (forest(2,A)|forest(5,e))-(forest(2,a)|forest(5,e))
                all_odd_comparisons += 1
    assert Fraction(4,3)*Fraction(16,15)*Fraction(48,47)==Fraction(1024,705)<Fraction(16,11)
    print('prime-step comparisons',covered,'all proper odd multiples',all_odd_comparisons)


def main():
    test_certificates()
    progression_check()
    check_strictness()
    bins = data['binary']
    fives = data['five']
    assert len(bins)==len(set(bins)) and all(allowed_binary(a) for a in bins)
    assert fives == [e for e in range(41,101) if allowed_five(e)]
    assert {a for a in range(1,397) if allowed_binary(a)} <= set(bins)
    p = 276*5**64-1
    A = 11*(p-1)//2
    assert prime(p) and p%24==11 and allowed_binary(A) and pow(2,A,p)==p-1
    assert (p+1)%5**65 != 0 and p not in forest(5,44)
    assert sum(factors[q+1].get(5,0) for q in forest(5,44)) == 4
    for j in range(1,6):
        assert allowed_binary(A*19**j)
    rows = [row(a,e) for a in bins for e in fives if not e%2 or odd_branch(a)]
    print('new factorizations',len(new_factors),'Pocklington',len(pocklington),'elliptic',len(elliptic))
    print('binary/five inputs',len(bins),len(fives))
    print('unresolved binary inputs',data['unresolved'])
    print('exhaustive base',sum(a<=396 for a in bins),sum(r[2]<=396 for r in rows),
          'hits',sum(r[2]<=396 and r[0]>=1 for r in rows))
    groups = {'odd_e':[r for r in rows if r[3]%2],
              'even_e':[r for r in rows if not r[3]%2],
              'even_e_odd_a':[r for r in rows if not r[3]%2 and r[2]%2]}
    lines = ['branch,a,e,B2,B5,B5_over_e,B2_over_a_plus_one']
    for tag,group in groups.items():
        front = summarize(tag,group)
        lines.extend(f'{tag},{a},{e},{b2},{b5},{x},{y}' for x,y,a,e,b2,b5 in front)
    csv = '\n'.join(lines)+'\n'
    if '--emit' in sys.argv:
        (HERE/'pareto.csv').write_text(csv)
    else:
        assert (HERE/'pareto.csv').read_text() == csv
    print('CERTIFIED_JOINT_GRID_PASS')


if __name__=='__main__':
    main()
