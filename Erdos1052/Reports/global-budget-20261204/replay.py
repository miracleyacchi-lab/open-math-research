"""Exact audit of fixed-source ordinary closure, weights and collision timings."""
from collections import Counter
from functools import cache
from fractions import Fraction
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import json

DATA = Path(__file__).with_name("pseudoforest_factors.json")
BASES = (2, 5)
KNOWN = (6, 60, 90, 87360, 146361946186458562560000)
DE = (5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38)
database = json.loads(DATA.read_text())
factors = {int(n): {int(p):v for p,v in f.items()} for n,f in database["factor"].items()}
witnesses = {int(n):{int(p):b for p,b in f.items()} for n,f in database["prime"].items()}


@cache
def prime(p):
    if p == 2:
        return True
    assert p >= 3 and p % 2 == 1
    fs = factors[p-1]
    assert all(2 <= r < p and e > 0 and prime(r) for r,e in fs.items())
    assert prod(r**e for r,e in fs.items()) == p-1
    assert set(witnesses[p]) == set(fs)
    for r,b in witnesses[p].items():
        assert 1 < b < p
        assert pow(b,p-1,p) == 1 and gcd(pow(b,(p-1)//r,p)-1,p) == 1
    return True


def check_reciprocal_constants():
    listed = sorted(p for h in range(1,8) for w in range(4)
                    if (p := 2**h * 5**w - 1) >= 3 and p != 5
                    and all(p%d for d in range(2,isqrt(p)+1)))
    assert listed == [3,7,19,31,79,127,199,499,1999]
    L = sum(Fraction(1,p) for p in listed)
    L += Fraction(256,255*128)*Fraction(5,4) + Fraction(1250,1249*500)
    assert L == Fraction(314325448689162019033,523049965361660958459)
    assert L < Fraction(601,1000)
    S0 = Fraction(13,6)*(Fraction(601,1000)-Fraction(38,429))
    assert S0 < Fraction(10,9) and S0 + Fraction(13,66) < Fraction(4,3)

    def exp_upper(x):
        return sum(x**j / factorial(j) for j in range(9)) + x**9/factorial(9)/(1-x/10)
    assert exp_upper(Fraction(4,3)) < Fraction(19,5)
    assert exp_upper(Fraction(10,9)) < Fraction(61,20)
    assert exp_upper(Fraction(13,66)) < Fraction(5,4)
    leaves3 = [p for h in range(1,11) for w in range(7)
               if (p := 2**h*3**w-1)>=3 and p!=3
               and all(p%d for d in range(2,isqrt(p)+1))]
    L3 = sum(Fraction(1,p) for p in leaves3)
    L3 += Fraction(2048*3,2047*2*1024)+Fraction(4374,4373*2*729)
    assert L3 < Fraction(6574,10000)
    saving5 = Fraction(7,65)-Fraction(1,19)
    saving11 = Fraction(7,143)-Fraction(1,43)
    assert Fraction(13,6)*(Fraction(6574,10000)-saving5-saving11) < Fraction(5,4)
    assert Fraction(55,96)*exp_upper(Fraction(5,4))<2
    mersenne = sum(Fraction(1,p) for p in (3,7,31,127))+Fraction(2,255)
    assert mersenne < Fraction(525,1000)
    assert Fraction(525,1000)+Fraction(22,210)<Fraction(630,1000)
    assert Fraction(525,1000)-Fraction(1,7)+Fraction(14,78)<Fraction(630,1000)
    assert saving5-(Fraction(1,5)-Fraction(7,39))>Fraction(34,1000)
    assert Fraction(13,6)*Fraction(596,1000)<Fraction(13,10)
    assert Fraction(33*50,32*49*2)*exp_upper(Fraction(13,10))<2



def validate():
    check_reciprocal_constants()
    for n,fs in factors.items():
        assert all(v > 0 and prime(p) for p,v in fs.items())
        assert prod(p**v for p,v in fs.items()) == n
    for n in KNOWN:
        assert prod(p**v+1 for p,v in factors[n].items()) == 2*n
        support = factors[n]
        for ell in support.keys() - {2}:
            if any(e > 1 for p,e in support.items() if p not in (2,ell)):
                continue
            a, e = support[2], support[ell]
            supply = Counter(factors[2**a+1])
            supply.update(factors[ell**e+1])
            expanded = set()
            while todo := supply.keys() - {2,ell} - expanded:
                for p in todo:
                    supply.update(factors[p+1])
                expanded.update(todo)
            assert expanded == support.keys() - {2,ell}
            assert supply[2] == a+1 and supply[ell] == e
            assert all(supply[p] == 1 for p in expanded)


def ordinary(n):
    return {p:v for p,v in factors[n].items() if p not in BASES}


def detached(n):
    depths = {p:0 for p in ordinary(n)}
    front = set(depths)
    while front:
        children = {p for t in front for p in ordinary(t+1)}
        front = children - depths.keys()
        depths.update({p: min(depths[t]+1 for t in depths if p in ordinary(t+1)) for p in front})
    supply = Counter(ordinary(n))
    for p in depths:
        supply.update(ordinary(p+1))
    return depths, supply


def evaluate(a,e):
    x, y = 2**a+1, 5**e+1
    # In rows even when a required forest property fails, include each true root once.
    m2 = prod(prod(p**v for p,v in ordinary(t+1).items()) for t in ordinary(x))
    dx,cx = detached(x)
    dy,cy = detached(y)
    U = dx.keys() | dy.keys()
    levels = {p:min(dx.get(p,10**6),dy.get(p,10**6)) for p in U}
    sources = [x,y]
    totals = Counter()
    for n in sources:
        totals.update(factors[n])
    first_duplicate = None
    first_overshoot = None
    def depth_check(depth):
        nonlocal first_duplicate,first_overshoot
        if first_duplicate is None and any(p not in BASES and v>1 for p,v in totals.items()):
            first_duplicate = depth
        if first_overshoot is None and (totals[2]>a+1 or totals[5]>e):
            first_overshoot = depth
    depth_check(0)
    for d in range(max(levels.values(),default=-1)+1):
        for p in sorted(U):
            if levels[p] == d:
                totals.update(factors[p+1])
        depth_check(d+1)
    assert set(ordinary(x)) <= U and set(ordinary(y)) <= U
    collisions = {p:totals[p]-1 for p in U if totals[p]>1}
    delta2 = a+1-totals[2]
    delta5 = e-totals[5]
    collision_product = prod(p**v for p,v in collisions.items())
    abundancy = prod([Fraction(x,2**a), Fraction(y,5**e)] + [Fraction(p+1,p) for p in U])
    assert Fraction(2)**(-delta2)*Fraction(5)**(-delta5)*collision_product == abundancy/2
    # Verify the theorem directly, without filtering rows on its conclusion.
    if collisions:
        excess = sum(collisions.values())
        assert Fraction(2)**delta2 * Fraction(5)**delta5 > Fraction(250,247)*Fraction(12,5)**(excess-1)
    assert (delta2 <= 0 and delta5 <= 0) == (not collisions and delta2 == 0 and delta5 == 0)
    terminal_roots = 0
    for z in sorted(U):
        ancestors = {z}
        for parent in sorted(U):
            if any(child in ancestors for child in ordinary(parent+1)):
                ancestors.add(parent)
        R = sum(v for source in sources for p,v in ordinary(source).items() if p in ancestors)
        branches = sum(sum(v for child,v in ordinary(p+1).items() if child in ancestors)-1
                       for p in ancestors if p != z)
        excess = sum(collisions.get(p,0) for p in ancestors)
        assert excess == R-1+branches
        if z == 3:
            terminal_roots = R
    return {
      "R3":terminal_roots,"E":sum(collisions.values()),"a":a,"e":e,"M2":m2,"V":len(U),"B2":totals[2],"B5":totals[5],
      "delta2":delta2,"delta5":delta5,"overlap":sorted(dx.keys() & dy.keys()),
      "internal2":sorted(p for p,v in cx.items() if v>1),
      "internal5":sorted(p for p,v in cy.items() if v>1),
      "collision":sorted(collisions),"depth_duplicate":first_duplicate,"depth_overshoot":first_overshoot,
      "C":collision_product,"A":abundancy,
      "perfect":not collisions and not delta2 and not delta5,
    }


def admissible_s(s):
    if s%2==0 or s%5==0 or s%9==0:
        return False
    return all(p%8 in (1,3) for p in range(2,s+1) if s%p==0 and
               all(p%d for d in range(2,isqrt(p)+1)))


def passive_e(e):
    return e>=41 and all(e%(2*d)!=d for d in DE) and all(e%p for p in (11497,18013,11071))


def timing(row):
    c,b = row["depth_duplicate"], row["depth_overshoot"]
    if c is None: return "neither" if b is None else "overshoot_only"
    if b is None: return "collision_only"
    if c == b: return "tie"
    return "collision_first" if c<b else "overshoot_first"


def summarize(rows):
    return {
      "rows":len(rows),
      "disjoint":sum(not r["overlap"] for r in rows),
      "simple_sources":sum(not r["internal2"] and not r["internal5"] for r in rows),
      "root3_minmax":[min(r["R3"] for r in rows),max(r["R3"] for r in rows)],
      "max_excess":max(r["E"] for r in rows),
      "no_duplicate":sum(not r["collision"] for r in rows),
      "budget_signs":dict(sorted(Counter(f"{(r['delta2']>0)-(r['delta2']<0)},{(r['delta5']>0)-(r['delta5']<0)}" for r in rows).items())),
      "timing":dict(sorted(Counter(timing(r) for r in rows).items())),
      "collision_at":dict(sorted(Counter(str(r["depth_duplicate"]) for r in rows).items())),
      "perfect":[[r["a"],r["e"]] for r in rows if r["perfect"]],
    }


def main():
    validate()
    for a,e in ((2,1),(6,1),(18,4)):
        assert evaluate(a,e)["perfect"]
    small = [evaluate(a,e) for a in range(1,33) for e in range(1,21)]
    print("small",len(small),[(r["a"],r["e"]) for r in small if r["perfect"]],
          "collision rows",sum(bool(r["collision"]) for r in small))
    rows = [evaluate(2*s,e) for s in range(1,90,2) if admissible_s(s) for e in range(1,92,6)]
    target = [r for r in rows if passive_e(r["e"]) and r["a"]>6]
    high = [r for r in target if r["M2"]>10_000*(r["a"]//2)**2]
    assert all(r["M2"]>0 for r in rows)
    print("certificate",len(factors),len(witnesses),max(witnesses).bit_length(),"bits")
    for name,group in (("full",rows),("H2-filter",target),("high",high)):
        print(name,json.dumps(summarize(group),sort_keys=True))
    for r in (evaluate(22,1),evaluate(22,4),evaluate(134,43),evaluate(22,43)):
        print("example",json.dumps({k:str(v) if isinstance(v,Fraction) else v for k,v in r.items()},sort_keys=True))
    nonoverlap = [[r["a"],r["e"]] for r in target if not r["overlap"]]
    print("target disjoint",nonoverlap)
    high_s = {r["a"]//2 for r in high}
    assert all(3 in r["overlap"] for r in high)
    print("high s",sorted(high_s))
    print("target e",sorted({r["e"] for r in target}))
    print("depth 2 boundary",[(r["a"],r["e"]) for r in target if r["depth_duplicate"]==2])
    print("BUDGET_COLLISION_PSEUDOFORESTS_PASS")


if __name__ == "__main__":
    main()
