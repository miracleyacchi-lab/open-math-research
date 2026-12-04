"""Certified row leakage and exact large-target capacity in earlier closed meshes.

All cutoff floors are enclosed by directed Decimal calculations.  Fractions and
products deciding membership, budgets, overrun and unused capacities are integers.
"""
from collections import Counter
from contextlib import redirect_stdout
from decimal import Decimal as D, getcontext, localcontext
from fractions import Fraction
from functools import cache
from io import StringIO
from math import gcd, isqrt, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "support-cuts-20261204"))
import verify_fully_closed_mesh as reservoir
import verify_joint_grid as old

getcontext().prec = 65
EXTRA = {
    (2,64): {274177:1, 67280421310721:1},
    (2,128): {59649589127497217:1, 5704689200685129054721:1},
    (3,64): {2:1, 1716841910146256242328924544641:1},
}
PREDECESSORS = {
    18533742247: ((2,1), (3,3), (181,1), (1896229,1)),
    733803839347: ((2,1), (3,1), (2203,1), (55515497,1)),
    67280421310721: ((2,8), (5,1), (47,1), (373,1), (2998279,1)),
    116503103764643: ((2,1), (7,1), (449,1), (18533742247,1)),
    926510094425921: ((2,6), (5,1), (17,1), (41,1), (193,1), (21523361,1)),
    59649589127497217: ((2,9), (116503103764643,1)),
    5704689200685129054721: ((2,9), (3,5), (5,1), (12497,1), (733803839347,1)),
    1716841910146256242328924544641:
        ((2,7), (5,1), (17,1), (41,1), (193,1), (21523361,1), (926510094425921,1)),
}
KNOWN = {
    6: {2:1,3:1}, 60: {2:2,3:1,5:1}, 90: {2:1,3:2,5:1},
    87360: {2:6,3:1,5:1,7:1,13:1},
    146361946186458562560000:
        {2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1},
}


@cache
def prime_extra(q):
    if q < 10**9:
        return q >= 2 and all(q % p for p in range(2, isqrt(q)+1))
    fac = PREDECESSORS[q]
    assert prod(p**v for p,v in fac) == q-1
    for p, v in fac:
        assert v > 0 and prime_extra(p)
        assert any(pow(b,q-1,q) == 1 and gcd(pow(b,(q-1)//p,q)-1,q) == 1
                   for b in range(2,101))
    return True


@cache
def row_factors(p,t):
    n = p**t+1
    if (p,t) in EXTRA:
        fac = EXTRA[p,t]
        assert all(prime_extra(q) for q in fac)
    elif n in old.factors:
        fac = old.factors[n]
        assert all(old.prime(q) for q in fac)
    elif t==3 and 10**7<=n and p<=1483:
        fac = Counter(reservoir.factor(p+1))
        fac.update(reservoir.factor(p*p-p+1))
    else:
        fac = reservoir.factor(n)
    assert prod(q**v for q,v in fac.items()) == n and all(v>=1 for v in fac.values())
    return fac


@cache
def cutoff(t):
    # kappa = 1/208. ln and exp are correctly rounded in Python's Decimal.
    assert t >= 2
    value = D(2*t)
    logv = value.ln()
    lo, hi = logv.next_minus(), logv.next_plus()
    llo, lhi = lo.ln().next_minus(), hi.ln().next_plus()
    ylo = ((lo/lhi).next_minus()/208).next_minus()
    yhi = ((hi/llo).next_plus()/208).next_plus()
    lower = (value * ylo.exp().next_minus()).next_minus()
    upper = (value * yhi.exp().next_plus()).next_plus()
    assert int(lower) == int(upper)
    return int(lower)


@cache
def primes_to(q):
    return [p for p in range(2,q+1) if all(p%d for d in range(2,isqrt(p)+1))]


def strip_small(n, q):
    for d in primes_to(q):
        while n%d == 0:
            n //= d
    return n


def mass(x):
    return D(x).ln()


def show(x):
    return f"{x:.9f}"


def row_profile(p,t,details=False):
    n = p**t+1
    f = row_factors(p,t)
    q = cutoff(t)
    big = prod(d**v for d,v in f.items() if d>q)
    assert big == strip_small(n,q)
    small = n//big
    if details:
        print("ROW",p,t,"floorQ",q,"number of distinct primes",len(f),
              "small product",small,"large/input",show(mass(big)/mass(n-1)),
              "leak/input",show(mass(small)/mass(n-1)))
        print("FACTORS",p,t, " * ".join(f"{d}^{v}" if v>1 else str(d)
                                        for d,v in sorted(f.items())))
    return mass(small)/mass(n-1)


def target_profile(rows,t,require_exact=False):
    # Output cutoff and split are independent parameters in the identity;
    # displayed comparison uses the same T in both tests.
    q = cutoff(t)
    source_high = input_high = source_low = input_low = 1
    odd_upper = hi_upper = lo_upper = 1
    all_supply = Counter()
    repeated_rows = singleton_rows = 0
    for p,e in rows.items():
        n = p**e+1
        f = row_factors(p,e)
        all_supply.update(f)
        big = prod(d**v for d,v in f.items() if d>q)
        assert big == strip_small(n,q)
        odd = n // 2**f.get(2,0)
        admissible = odd if odd>q else 1
        odd_upper *= admissible
        if e>=t:
            source_high *= big
            input_high *= n-1
            hi_upper *= admissible
        else:
            source_low *= big
            input_low *= n-1
            lo_upper *= admissible
        if big>1:
            if e==1: singleton_rows+=1
            else: repeated_rows+=1
    assert set(all_supply) <= set(rows)
    assert all_supply[2] == rows[2]+1
    target = prod(p**e for p,e in rows.items() if p>q)
    over = prod(p**max(0,all_supply[p]-e) for p,e in rows.items() if p>q)
    missing = prod(p**max(0,e-all_supply[p]) for p,e in rows.items() if p>q)
    assert source_high*source_low*missing == target*over
    assert hi_upper % source_high == 0 and lo_upper % source_low == 0
    assert hi_upper*lo_upper == odd_upper
    if require_exact:
        assert all(all_supply[p] == e+(p==2) for p,e in rows.items())
        assert over == missing == 1 and target == source_high*source_low
    return [q,*(show(mass(z)) for z in (input_high,source_high,source_low,target,over,missing,
                                          odd_upper//(source_high*source_low))),
            repeated_rows,singleton_rows]




# Low rows promoted from singletons; sorted-list constants give the exact witness,
# so verification needs no numerical subset-sum search.
PROMOTIONS = (
    1483,1481,1471,1459,1453,1451,1439,1429,1427,1423,1409,1381,1367,1361,
    1321,1319,1307,1303,1291,1289,1283,1279,1259,1249,1237,1231,1223,1217,
    1213,1201,1193,1187,1181,1171,1163,1153,1129,1123,1117,1103,1097,1093,
    1069,1063,1049,1039,1033,1021,1019,1009,997,991,977,971,967,953,947,
    941,937,929,919,911,881,839,
)
NEUTRAL_SQUARES = (
    1433,1301,1297,1277,1229,1013,857,853,701,593,577,557,421,401,
    317,293,233,149,
)


def fixed_shell():
    a = 729
    q = cutoff(a)
    low = {2:a}
    for p in primes_to(q)[1:]:
        e = 1
        while p**(e+1) < 2*q:
            e += 1
        low[p] = e
    for p in PROMOTIONS:
        assert low[p] == 1
        low[p] = 2 if p%4 == 1 else 3
    low[5] = 1
    for p in NEUTRAL_SQUARES:
        assert low[p] == 1 and p%4 == 1
        low[p] = 2

    # Simultaneous update at all large primes. Only this finite orbit is claimed.
    high = {}
    for step in range(25):
        rows = {**low, **high}
        incoming = Counter()
        for p,t in rows.items():
            incoming.update(row_factors(p,t))
        next_high = {p:e for p,e in incoming.items() if p>q}
        if high == next_high:
            break
        high = next_high
    else:
        raise AssertionError("fixed point not found")
    n = prod(p**t for p,t in rows.items())
    sigma = prod(p**t+1 for p,t in rows.items())
    assert set(incoming)<=set(rows) and max(rows.values())==a
    assert incoming[2]==a+1 and all(incoming[p]==rows[p] for p in high)
    assert all(row_factors(p,t) and p in incoming for p,t in high.items())
    stats = target_profile(rows,a)
    assert stats[5:7]==["0.000000000","0.000000000"]
    gap = Fraction(2*n-sigma,n)
    assert Fraction(532866,10**18) < gap < Fraction(532867,10**18)
    m = sum(t>1 or row_factors(p,1).get(2)!=1 or sum(row_factors(p,1).values())!=2
            for p,t in rows.items() if p>2)
    assert (n.bit_length(),len(rows),m,len(high),incoming[3],rows[3])==(7721,392,361,157,243,7)
    assert [(p,t) for p,t in high.items() if t>1]==[(1721,2)]
    print("FIXED_SHELL a,m,floorQ,support,high count,N bits",a,m,q,len(rows),len(high),n.bit_length())
    print("FIXED_SHELL gap in (532866,532867)*10^-18; at 3 numerator,target", incoming[3],rows[3])
    print("FIXED_SHELL high fixed after updates",step,"cut:",*stats)

def main():
    cases = sorted({(2,t) for t in old.data["binary"] if t>=20}
                   | {(5,t) for t in old.data["five"]}
                   | {(2,t) for t in (81,243,729)}
                   | set(EXTRA))
    print("kappa=1/208; rows T=t>=20, complete certified factorizations")
    losses = [(row_profile(p,t),p,t) for p,t in cases]
    for p in sorted({p for p,t in cases}):
        subset = sorted(x for x in losses if x[1]==p)
        print("SWEEP",p,"rows",len(subset),"lowest,highest leak/input",
              [(t,show(v)) for v,_,t in (subset[0],subset[-1])])
    for p,t in [(2,64),(2,128),(3,64),(5,92),(2,243),(2,729),(2,961),(2,978),(2,1122)]:
        row_profile(p,t,details=True)

    print("TARGET after (N or a),T: floorQ M_high F_high F_low C_overQ "
          "overrun shortfall U_minus_F repeat-suppliers singleton-suppliers")
    # Formula with real logs starts at T=2. 6 is checked at T=2 with no high parent.
    for n,rows in KNOWN.items():
        assert prod(p**t for p,t in rows.items()) == n
        assert prod(p**t+1 for p,t in rows.items()) == 2*n
        for t in sorted({2, max(2,max(rows.values()))}):
            print("KNOWN",n,t,*target_profile(rows,t,True))
    for a in (9,27,81,243,729):
        with redirect_stdout(StringIO()):
            _,odd = reservoir.mesh(a)
        rows = {2:a, **odd}
        for t in sorted({2, max(2,max(odd.values())), max(2,isqrt(a)), a}):
            print("MESH",a,t,*target_profile(rows,t))
    fixed_shell()


if __name__ == "__main__":
    main()

