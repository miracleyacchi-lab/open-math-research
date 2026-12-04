"""Exact packet-tail and programmable-transfer arithmetic checks."""
from fractions import Fraction
from math import gcd, isqrt, prod


def prime(p):
    return p >= 2 and (p == 2 or p % 2 and all(p % j for j in range(3, isqrt(p) + 1, 2)))


def factor(n):
    result = {}
    j = 2
    while j*j <= n:
        while n % j == 0:
            result[j] = result.get(j, 0)+1
            n //= j
        j = 3 if j == 2 else j+2
    if n > 1:
        result[n] = 1
    return result


def divisors(n):
    ds = [1]
    for q, e in factor(n).items():
        ds = [d*q**j for d in ds for j in range(e+1)]
    return ds


def phi(n):
    return prod((q-1)*q**(e-1) for q, e in factor(n).items())


def packet_checks(t):
    u = t // (t & -t)
    dist = {u//d: Fraction(phi(d),u) for d in divisors(u)}
    assert sum(dist.values()) == 1
    for r, v in factor(u).items():
        for j in range(1,v+1):
            assert sum(mass for x,mass in dist.items() if x % r**j == 0) == Fraction(1,r**j)
    # Exact moment-generating polynomial at X's prime exponents:
    # replace each factor r by an independent positive rational point.
    pts = {r: Fraction(r+2,3) for r in factor(u)}
    lhs = sum(w*prod(pts[r]**j for r,j in factor(x).items()) for x,w in dist.items())
    rhs = prod(1 + sum(Fraction(1,r**j)*(pts[r]**j-pts[r]**(j-1))
                     for j in range(1,v+1)) for r,v in factor(u).items())
    assert lhs == rhs


def prime_class(r, t, e):
    if e == 0:
        return (1, r)
    def order(g):
        return next(d for d in sorted(divisors(r-1)) if pow(g,d,r) == 1)
    a = next(i for i in range(1,r) if order(i) == 2*t)
    mod = r
    for j in range(1,e+1):
        lifts = [a + k*mod for k in range(r)]
        roots = [v for v in lifts if pow(v,t,mod*r) == mod*r-1]
        assert len(roots) == 1
        a = roots[0] if j < e else next(v for v in lifts if v != roots[0])
        mod *= r
    return (a, mod)


def row_example():
    rows = []
    bases = []
    ts = [4,8,4]
    marked = [17,97]
    table = [[1,0],[2,1],[0,1]]
    for i,(t,vec) in enumerate(zip(ts,table)):
        offset,step = 1,420
        for r,e in zip(marked,vec):
            b,m = prime_class(r,t,e)
            offset += step*((b-offset)*pow(step,-1,m) % m)
            step *= m
        k = 0
        while True:
            p = offset+k*step
            k += 1
            if not prime(p) or p in bases:
                continue
            x = p**t+1
            if all(gcd(x,old) == 2*prod(r**min(a,b) for r,a,b in zip(marked,vec,table[j]))
                   for j,old in enumerate(rows)):
                break
        assert x % 4 == 2 and gcd(x,210) == 2
        for r,e in zip(marked,vec):
            assert x % r**e == 0 and x % r**(e+1) != 0
        bases.append(p)
        rows.append(x)
        print("t, p, marked multiplicities, exact certified leakage prime part",t,p,vec,2)


def main():
    for n in [6,60,90,87360,146361946186458562560000]:
        rows = factor(n)
        assert prod(p**t+1 for p,t in rows.items()) == 2*n
        arrivals = {}
        for p,t in rows.items():
            packet_checks(t)
            for q,v in factor(p**t+1).items():
                arrivals[q] = arrivals.get(q,0)+v
            if p % 4 == 1:
                assert (p**t+1)%4 == 2
        assert arrivals == factor(2*n)
        print("known",n,"max exponent",max(rows.values()),"all arrivals exact")
    for t in range(1,1001):
        packet_checks(t)
    row_example()
    print("1000 exact packet generating functions; 5 complete known controls; three-row CRT matrix passed")


if __name__ == "__main__":
    main()
