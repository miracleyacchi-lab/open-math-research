"""Independent exact tests of unary slack and matching non-overlap cuts."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod
from random import Random


@cache
def factor(n):
    ans = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            ans[d] = ans.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        ans[n] = 1
    return ans


@cache
def primitive(p, b):
    n = 2*b
    return {q:w for q,w in factor(p**b + 1).items() if q>2 and
            all(pow(p,n//r,q) != 1 for r in factor(n))}


def path(mults, end):
    top = end
    for h,w in reversed(mults):
        top = 2**h * 5**w * top - 1
    scale, slack, weighted, intercept = 1, 0, 0, 0
    for h,w in mults:
        m = 2**h * 5**w
        slack += scale*(m-2)
        intercept += scale
        weighted += scale*(2*(h-1) + 8*w)
        scale *= m
    assert scale == 2**sum(h for h,_ in mults)*5**sum(w for _,w in mults)
    assert top-1 == scale*(end-1)+slack
    assert scale-1-slack == intercept and weighted <= slack
    if mults:
        assert scale*(end-1)+1+weighted <= top < scale*end
    return top


def has_matching(sets):
    if not sets:
        return True
    return any(has_matching([s-{q} for s in sets[1:]]) for q in sets[0])


def test_family(rows):
    targets = [primitive(p,b) for p,b in rows]
    sizes = [prod(q**w for q,w in d.items()) for d in targets]
    cap = []
    for i,(p,b) in enumerate(rows):
        heights = [(p*r)**isqrt(2*lcm(b,d)) for r,d in rows if r!=p]
        cap.append(max([1, *heights]))
        for j,(r,d) in enumerate(rows[:i]):
            if r == p:
                assert set(targets[i]).isdisjoint(targets[j])
                continue
            both = gcd(p**b+1,r**d+1)
            odd = both // (both & -both)
            k = len(factor(odd))
            assert odd <= (p*r)**isqrt(2*lcm(b,d)**k)
            for q in targets[i].keys() & targets[j].keys():
                assert q**min(targets[i][q], targets[j][q]) <= (p*r)**isqrt(2*lcm(b,d))
    passed = all(a>c**(len(rows)-1) for a,c in zip(sizes,cap))
    if passed:
        assert has_matching([set(d) for d in targets])
    return passed


def known_controls():
    known = (6,60,90,87360,146361946186458562560000)
    for n in known:
        f = factor(n)
        assert prod(p**b+1 for p,b in f.items()) == 2*n
        supply = Counter()
        for p,b in f.items():
            supply.update(factor(p**b+1))
        assert all(supply[q] == f[q]+(q==2) for q in supply.keys() | f.keys())
        paths = 0
        ordinary = {p for p,b in f.items() if p not in (2,5) and b==1}
        for top in ordinary:
            q, mults = top, []
            while True:
                counts = factor(q+1)
                others = [(r,v) for r,v in counts.items() if r not in (2,5)]
                if len(others)!=1 or others[0][1]!=1 or others[0][0] not in ordinary:
                    break
                mults.append((counts[2], counts.get(5,0)))
                q = others[0][0]
                assert path(mults,q)==top
                paths += 1
        rows = [(p,b) for p,t in f.items() for b in range(2,t+1) if t%b==0 and t//b%2]
        for p,b in rows:
            assert primitive(p,b).keys() <= f.keys()
        subsets = sum(1 for k in range(len(rows)+1) for rr in combinations(rows,k)
                      if test_family(rr) in (True, False))
        print('known',n,'packets',len(rows),'all subsets',subsets,'nonempty unary paths',paths)


def controls():
    known_controls()
    rng = Random(1052)
    for _ in range(2000):
        path([(rng.randrange(1,7),rng.randrange(5)) for _ in range(rng.randrange(16))],
             rng.randrange(2,5000))
    pool = [(p,b) for p in (2,3,5,7,11,13) for b in range(2,9)]
    checked, passed = 0, 0
    for _ in range(4000):
        s = rng.sample(pool,rng.randrange(1,6))
        checked += 1
        passed += test_family(s)
    rank_checks = 0
    for t in (2,3,4,5,6,7,8,9):
        bases = [2,3,5,7,11,13,17,19,23,29,31,37,41,43]
        for q in set().union(*(primitive(p,t).keys() for p in bases)):
            incoming = sorted(((primitive(p,t)[q],p) for p in bases if q in primitive(p,t)), reverse=True)
            for i,(v,_) in enumerate(incoming,1):
                for j in range(1,i+1):
                    k = 0
                    while (k+1)**j<=2*t: k+=1
                    assert q**v<=prod(p for _,p in incoming[:j])**k
                    rank_checks+=1
    print('ranked common-target overlap inequalities',rank_checks)
    assert primitive(3,2).keys() & primitive(7,2).keys() == {5}
    for t, bases in [(128,[3,7]),(256,[2,3,5]),(512,[3,5,7,11])]:
        # Prime-power order n=2t; every odd divisor automatically has this order.
        vals = [(p**t+1)//(2 if p%2 else 1) for p in bases]
        for p,a in zip(bases,vals):
            assert all(a > ((p*r)**isqrt(2*t))**(len(bases)-1) for r in bases if r!=p)
        print('full-order matching without factoring t,h',t,len(bases))
    print('random paths 2000 random packet families',checked,'satisfying sufficient cut',passed)

if __name__ == '__main__':
    controls()
