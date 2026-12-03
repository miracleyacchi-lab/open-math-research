"""Test all exponents at a single repeated five and at most seven anchors."""
from fractions import Fraction as Q
from functools import cache
from math import prod
from verify_three_runs import prefixes, prime, valid_anchor


def T(a):
    return Q(2 ** (a+1), 2**a + 1)


def v_two(n):
    return (n & -n).bit_length() - 1


def abundance(run):
    return prod(1+Q(1,p) for p in run)


@cache
def factors(n):
    res = []
    j = 3
    while n % 2 == 0:
        n //= 2
    while j*j <= n:
        while n % j == 0:
            res.append(j)
            n //= j
        j += 2
    if n > 1:
        res.append(n)
    return tuple(res)


def core_options(V):
    lower = T(11)*Q(1530,1532)/V
    options = [(b,tuple(tuple(r) for r in prefixes(b))) for b in range(7,1001,2)
               if prime(b) and valid_anchor(b,1)]
    weights = sorted((abundance(r[-1]) for _,r in options), reverse=True)
    assert weights[2] > Q(1001,999)
    assert Q(4,3)*prod(weights[:3])*Q(1001,999) < lower
    # At most 4 nonbase retained runs. Each must be rooted in this table.
    def visit(todo, needed, fixed, C, incoming):
        if not needed:
            if C > lower:
                yield fixed, C
            return
        tail = sorted((abundance(r[-1]) for _,r in todo),reverse=True)[:needed]
        if len(tail)<needed or C*prod(tail)<=lower:
            return
        for i,(_,runs) in enumerate(todo):
            for run in runs:
                if any(set(run)&set(r) for r in fixed):
                    continue
                nex=[q for p in run for q in factors(p+1) if q!=5]
                if len(set(nex))!=len(nex) or set(nex)&incoming:
                    continue
                value=C*abundance(run)
                if value<2:
                    yield from visit(todo[i+1:],needed-1,fixed+(run,),value,incoming|set(nex))
    yield from visit(options,4,(),Q(4,3),set())


def solve(emin=6, fixed=False):
    V = 1+Q(1,5**emin)
    cs=list(core_options(V))
    max_cap=full=smooth=0
    matches=[]
    for rays,C in cs:
        V0 = V if fixed else Q(1)
        if C*V0>=2:
            continue
        a=11
        while T(a)<=C*V0:
            a+=1
        assert C*V<T(a)
        cap=((T(a)+C*V)/(T(a)-C*V)).__floor__()
        max_cap=max(cap,max_cap)
        known={3,5}|{p for r in rays for p in r}
        for x in range(1531,cap+1,2):
            if x in known or not prime(x) or not valid_anchor(x,1):
                continue
            for run in prefixes(x):
                if run[-1]<=20000 or set(run)&known:
                    continue
                full+=1
                support=known|set(run)
                A=sum(v_two(p+1) for p in support if p!=5)
                if A<11:
                    continue
                n=2**A+1
                for p in support:
                    while n%p==0:
                        n//=p
                if n>1:
                    continue
                smooth+=1
                h=Q(2,(1+Q(1,2**A))*C*abundance(run))-1
                if h.numerator!=1 or h.denominator<5**emin:
                    continue
                n=h.denominator
                e=0
                while n%5==0:
                    n//=5
                    e+=1
                if n==1 and (not fixed or e==emin):
                    matches.append((A,e,rays,tuple(run)))
    print('e',emin if fixed else f'>={emin}', 'cores',len(cs),'last root <=',max_cap,
          'large geometries',full,'binary passes',smooth,'exact matches',matches)
    assert not matches


@cache
def next_root_cap(value, remaining):
    a = 11
    while T(a) <= value:
        a += 1
    target = T(a)

    def possible(b):
        return value * Q(b + 1, b - 1) ** remaining > target

    hi = 2
    while possible(hi):
        hi *= 2
    lo = 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if possible(mid):
            lo = mid
        else:
            hi = mid
    return lo


def verify_square():
    exponent = 2
    visited = [0] * 6
    ceilings = [0] * 6
    solutions = []
    initial = Q(4, 3) * (1 + Q(1, 5**exponent))
    # The five-source 26 already supplies 13.
    supplied = {13}

    def visit(support, used, value, previous, remaining, chosen):
        if value >= 2:
            return
        visited[remaining] += 1
        if remaining == 0:
            a = sum(v_two(p + 1) for p in support if p != 5)
            if value * (1 + Q(1, 2**a)) == 2:
                solutions.append((a, chosen))
            return
        bound = next_root_cap(value, remaining)
        ceilings[remaining] = max(ceilings[remaining], bound)

        divisors = [1]
        for p in sorted(support - {5} - used):
            divisors.extend([p * d for d in divisors])
        candidates = set()
        for odd_part in divisors:
            base = 2 * odd_part
            while base <= bound + 1:
                for w in range(exponent + 1):
                    b = base * 5**w - 1
                    if b > bound:
                        break
                    if b > previous and b not in support and prime(b) and valid_anchor(b, 1):
                        candidates.add(b)
                base *= 2
        for b in candidates:
            for path in prefixes(b):
                if support.intersection(path):
                    continue
                incoming = [p for q in path for p in factors(q + 1) if p != 5]
                if len(incoming) != len(set(incoming)) or used.intersection(incoming):
                    continue
                visit(support | set(path), used | set(incoming), value * abundance(path),
                      b, remaining - 1, chosen + (path,))

    for m in range(2, 8):
        visit({3, 5}, supplied, initial, 5, m - 2, ())
    print("e=2, visited by remaining paths", visited, "root caps", ceilings, "exact matches", solutions)
    assert not solutions


if __name__ == '__main__':
    verify_square()
    for exponent in (3, 4, 5):
        solve(exponent, True)
    solve()
    solve(41)
