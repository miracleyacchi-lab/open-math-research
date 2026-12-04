"""Exact small-prime collisions and dyadic budget bounds on the previous grid."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import csv
import io
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'joint-budgets-20261204'))
import verify_joint_grid as grid

SMALL = (3, 7, 11, 13, 17, 19, 23, 29, 31)
KNOWN = {
    6: {2: 1, 3: 1},
    60: {2: 2, 3: 1, 5: 1},
    90: {2: 1, 3: 2, 5: 1},
    87360: {2: 6, 3: 1, 5: 1, 7: 1, 13: 1},
    146361946186458562560000: {2:18,3:1,5:4,7:1,11:1,13:1,
                              19:1,37:1,79:1,109:1,157:1,313:1},
}


def val(n, p):
    t = 0
    while n % p == 0:
        n //= p
        t += 1
    return t


def known_controls():
    for n, powers in KNOWN.items():
        assert all(grid.prime(p) for p in powers)
        assert prod(p**t for p,t in powers.items()) == n
        sources = [p**t + 1 for p,t in powers.items()]
        assert prod(sources) == 2*n
        for r in (2, 5, *SMALL):
            supply = sum(val(b, r) for b in sources)
            assert supply == powers.get(r, 0) + (r == 2)
        ordinary = powers.keys() - {2, 5}
        if 5 in powers and all(powers[p] == 1 for p in ordinary):
            assert ordinary == grid.forest(2, powers[2]) | grid.forest(5, powers[5])
            if powers[5] % 2:
                assert 3 in ordinary and all(p % 3 == 1 for p in ordinary - {3})
                assert all((val(p+1,2)+val(p+1,5)) % 2 == (p != 3) for p in ordinary)
        print('known', n, 'small and dyadic budgets exact')


def five_depths(e):
    """Cumulative deliveries to 3, starting with the unexpanded primary source."""
    source = grid.factors[5**e+1]
    levels = [source.get(3,0)]
    pending = set(source) - {2,5}
    done = set()
    while pending:
        done.update(pending)
        reached = set()
        s = levels[-1]
        for p in pending:
            factors = grid.factors[p+1]
            s += factors.get(3,0)
            reached.update(factors)
        levels.append(s)
        pending = reached - done - {2,5}
    assert done == grid.forest(5,e)
    return levels


def economical_paths(e):
    """Shortest witnesses among those minimizing the largest required root."""
    paths = {}
    for root in sorted(grid.factors[5**e+1].keys() - {2,5}):
        todo = [(root,)]
        while todo:
            path = todo.pop()
            p = path[-1]
            key = (root,len(path),path)
            old = paths.get(p)
            if old is not None and (old[0],len(old),old) <= key:
                continue
            paths[p] = path
            todo.extend(path+(q,) for q in grid.factors[p+1] if q not in (2,5))
    candidates = sorted(path for p,path in paths.items() if (p+1)%3 == 0)
    direct = val(5**e+1,3)
    choices = (choice for count in range(3) for choice in combinations(candidates,count)
               if direct+sum(val(path[-1]+1,3) for path in choice) >= 2)
    return min(choices,key=lambda z: (max((p[0] for p in z),default=0),sum(map(len,z)),z))


def check_paths(e, paths):
    # This step uses only primality certificates and little modular powers. It
    # does not assume knowledge of the entire five-source factorization.
    suppliers = set()
    direct = val(5**e+1,3)
    for path in paths:
        assert all(p not in (2,5) and grid.prime(p) for p in path)
        assert pow(5,e,path[0]) == path[0]-1
        assert all((x+1)%y == 0 for x,y in zip(path,path[1:]))
        assert path[-1] not in suppliers
        suppliers.add(path[-1])
    assert direct+sum(val(p+1,3) for p in suppliers) >= 2


def inventories(a,e):
    labels = grid.forest(2,a) | grid.forest(5,e)
    sources = [grid.factors[2**a+1],grid.factors[5**e+1]]
    shifts = [grid.factors[p+1] for p in labels]
    all_rows = sources + shifts
    c = Counter()
    for fact in all_rows:
        c.update(fact)
    assert set(c) - {2,5} == labels
    # Keep power and parent multiplicities separate. The latter counts each
    # source block and each distinct ordinary parent once, even at high powers.
    parents = {r:sum(r in f for f in all_rows) for r in SMALL}
    within = {r:sum(max(0,f.get(r,0)-1) for f in all_rows) for r in SMALL}
    for r in SMALL:
        assert c[r] == parents[r] + within[r]
    f = prod(Fraction(p+1,p) for p in labels)
    norm = Fraction((2**a+1)*(5**e+1),2**(a+1)*5**e)
    duplicate = prod(p**(c[p]-1) for p in labels)
    assert Fraction(2)**(a+1-c[2])*Fraction(5)**(e-c[5]) == duplicate / (norm*f)
    return labels,c,parents,within


@cache
def eligible_products(q, limit):
    """Products for 0,...,limit smallest ordinary primes strictly above q."""
    result = [Fraction(1)]
    p = q
    while len(result) <= limit:
        p += 2
        if p != 5 and all(p % n for n in range(3,isqrt(p)+1,2)):
            result.append(result[-1]*Fraction(p+1,p))
    return result


def ceil_log2(x):
    assert x > 0
    u,v = x.numerator,x.denominator
    shift = u.bit_length() - v.bit_length()
    # Compare u/v with 2**shift in integer arithmetic, also at negative shift.
    above = (u << max(0,-shift)) > (v << max(0,shift))
    return shift + above


def lower_deficit(a,e,q,c,t,limit):
    """Uses the certified lower charges at <=q and B5 >= e+t only."""
    known = [r for r in SMALL if r <= q and c[r]]
    # Tables below only use this full prefix. Every ordinary prime <=q occurs,
    # hence all unknown vertices exceed q without additional assumptions.
    assert known == [r for r in SMALL if r <= q]
    fixed_abundance = prod(Fraction(r+1,r) for r in known)
    fixed_cost = sum(val(r+1,2) for r in known)
    weight = prod(r**(c[r]-1) for r in known)
    norm = Fraction((2**a+1)*(5**e+1),2**(a+1)*5**e)
    prefix = eligible_products(q,limit)
    d = 0
    while True:
        capacity = a - d - fixed_cost
        assert capacity >= 0
        bound = ceil_log2(5**t*weight/(norm*fixed_abundance*prefix[capacity]))
        if bound <= d:
            return d
        d = bound


def main():
    grid.test_certificates()
    known_controls()
    bins, fives = grid.data['binary'], grid.data['five']
    min_depth = {}
    print('e, minimum ordinary expansion depth detecting repeated 3, full five-only v3')
    for e in fives:
        levels = five_depths(e)
        min_depth[e] = next(i for i,s in enumerate(levels) if s >= 2)
        print(e,min_depth[e],levels[-1])
    paths = {str(e):economical_paths(e) for e in fives}
    path_file = HERE / 'five_source_witnesses.json'
    if '--emit' in sys.argv:
        path_file.write_text(json.dumps(paths,indent=2)+'\n')
    assert path_file.read_text() == json.dumps(paths,indent=2)+'\n'
    for e, witnesses in json.loads(path_file.read_text()).items():
        check_paths(int(e), witnesses)
    all_rows = [grid.row(a,e) for a in bins for e in fives if not e%2 or grid.odd_branch(a)]
    hits = sorted(((a,e,b2,b5) for x,y,a,e,b2,b5 in all_rows if x >= 1))
    assert len(all_rows) == 2700 and len(hits) == 32
    observations, caps, caps_bonus = [],{},{}
    by_prime = {r:[] for r in SMALL}
    max_a = max(bins)
    for a,e,b2,b5 in hits:
        labels,c,parents,within = inventories(a,e)
        assert (c[2],c[5]) == (b2,b5)
        row = {'a':a,'e':e,'B2':b2,'B5':b5,'n':len(labels),
               'B2_ratio':str(Fraction(b2,a+1)),
               'all_excess':sum(c[p]-1 for p in labels),
               'small_excess':sum(max(0,c[r]-1) for r in SMALL)}
        for r in SMALL:
            assert c[r] >= 2
            row['v'+str(r)] = c[r]
            row['parents'+str(r)] = parents[r]
            row['within'+str(r)] = within[r]
            by_prime[r].append((c[r],parents[r]))
            for bonus,results in ((0,caps),(b5-e,caps_bonus)):
                d = lower_deficit(a,e,r,c,bonus,max_a)
                assert a+1-b2 >= d
                results.setdefault(r,[]).append((Fraction(a+1-d,a+1),a,e))
                if r == SMALL[-1]:
                    row['cap_known_surplus' if results is caps_bonus else 'cap_B5_ge_e'] = str(Fraction(a+1-d,a+1))
        observations.append(row)
    buf = io.StringIO(newline='')
    writer = csv.DictWriter(buf,fieldnames=list(observations[0]),lineterminator='\n')
    writer.writeheader()
    writer.writerows(observations)
    path = HERE / 'small_collisions.csv'
    if '--emit' in sys.argv:
        path.write_text(buf.getvalue())
    else:
        assert buf.getvalue() == path.read_text()
    for r in SMALL:
        charges,suppliers = zip(*by_prime[r])
        print('prime',r,'v range',min(charges),max(charges),'parent range',min(suppliers),max(suppliers),
              'prefix maximum certified ratio',max(caps[r]),'with five surplus',max(caps_bonus[r]))
    print('small excess',min(r['small_excess'] for r in observations),max(r['small_excess'] for r in observations))
    print('max ratio',max((Fraction(r['B2_ratio']),r['a'],r['e']) for r in observations))
    print('SMALL_SUPPLY_PASS')


if __name__ == '__main__':
    main()
