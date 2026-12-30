"""Finite checks for local.md. Python 3.9+, standard library, assertions required."""
from fractions import Fraction as F
from math import prod, isqrt, lcm
from itertools import product
from collections import Counter

if not __debug__:
    raise RuntimeError("assertions required")

def factor(x):
    out = {}
    p = 2
    while p*p <= x:
        while x % p == 0:
            out[p] = out.get(p, 0) + 1
            x //= p
        p += 1 if p == 2 else 2
    if x > 1:
        out[x] = 1
    return out

def threshold(q):
    # For the small test inputs.
    return 1 << (1 << isqrt(q.bit_length() - 1))

def ceil_log2(x):
    assert x > 0
    return (x - 1).bit_length()

def ceil_rat(r):
    return -(-r.numerator // r.denominator)

def check_solution(n):
    fs = factor(n)
    assert prod(q**e for q, e in fs.items()) == n
    assert prod(q**e+1 for q, e in fs.items()) == 2*n
    row = {q:q**e for q,e in fs.items() if q != 2}
    starts = {q for q in row if 2*q-1 not in row.values()}
    ordinary = {p for p,x in row.items() if p == x}
    counts = Counter(q for p in ordinary for q in factor(p+1) if q != 2)
    assert all(c <= fs[q] for q,c in counts.items())
    H = {q for q,c in counts.items() if c > threshold(q)}
    D = sum(not (x%4 == 1 and sum(factor((x+1)//2).values()) == 1) for x in row.values())
    assert len(starts) == D
    b = ceil_log2(4+D)
    v = 1+ceil_log2(b)
    M = sum((F(1,q) for q in H & starts if q <= 1 << (v*v)),F(0))
    N = sum(row[q] <= v for q in starts)
    Z = N+ceil_rat(M)
    R = starts-ordinary
    O = starts&ordinary
    def size(t):
        return 1+ceil_log2(ceil_log2(t+4))
    c1 = Counter(q for p in O for q in factor(p+1) if q!=2)
    assert all(c <= counts[q] for q,c in c1.items())
    M1 = sum((F(1,q) for q in R if q <= 1 << (size(len(O))**2) and c1[q]>threshold(q)),F(0))
    Z1 = sum(q<=size(len(O)) for q in O)+sum(row[q]<=size(len(R)) for q in R)+ceil_rat(M1)
    assert Z1 <= Z
    # Every start recognized from a finite cut really is a start.
    full = set(row.values()) | {2**fs[2]}
    for i in range(1, max(full).bit_length()+1):
        t = 1 << i
        kept = {x for x in full if x <= t}
        forced = {q for q,x in row.items() if x in kept and 2*q-1 <= t and 2*q-1 not in kept}
        assert forced <= starts
        ratio = prod(F(x+1,x) for x in kept)
        assert 0 <= 1-ratio/2 <= sum(F(1,x) for x in full-kept)
        assert (ratio < 2) == bool(full-kept)
    print("n",n,"D",D,"v",v,"starts",sorted(starts),"H",sorted(H),"N",N,"M",M,"Z",Z,"S1",sorted(O),"Z1",Z1)
    return Z

def check_sieve():
    # Verify the weights, the exact diagonal form and the error term
    # with deliberately small product and nontrivial truncations.
    primes = (3,5,7,11,13)
    divs = {prod(s):s for k in product([0,1],repeat=len(primes))
            for s in [tuple(p for p,bit in zip(primes,k) if bit)]}
    cases = 0
    for nu in product([1,2],repeat=len(primes)):
        h = {p:F(v,p) for p,v in zip(primes,nu)}
        hd = {d:prod((h[p] for p in s),start=F(1)) for d,s in divs.items()}
        gd = {d:prod((h[p]/(1-h[p]) for p in s),start=F(1)) for d,s in divs.items()}
        mu = {d:(-1)**len(s) for d,s in divs.items()}
        for R in (1,5,16,32,128,1001):
            ds = [d for d in divs if d <= R]
            G = sum(gd[d] for d in ds)
            weights = {d:sum(mu[l//d]*mu[l]*gd[l] for l in ds if l%d==0)/(G*hd[d]) for d in ds}
            assert weights[1] == 1 and all(abs(v)<=d for d,v in weights.items())
            assert sum(weights[d]*weights[e]*hd[lcm(d,e)] for e in ds for d in ds)==1/G
            assert all(sum(hd[d]*weights[d] for d in ds if d%l==0)==mu[l]*gd[l]/G for l in ds)
            X=128
            bad = [prod(p for p,v in zip(primes,nu) if m%p==0 or (v==2 and (m+1)%p==0))
                   for m in range(X,2*X)]
            majorant = sum(sum(weights[d] for d in ds if b%d==0)**2 for b in bad)
            err = sum(abs(weights[d]*weights[e])*hd[lcm(d,e)]*lcm(d,e) for d in ds for e in ds)
            assert bad.count(1) <= majorant and abs(majorant-X/G) <= err <= R**6
            cases += 1
    print("Selberg truncations checked",cases)

def check_scales():
    # Integer endpoint checks for dyadic blocks, distinct from the general proof.
    for m in range(20,2049):
        ell=(m-2)**2
        assert (m+1)**2 <= 4*ell and 128*ell <= 1 << m
        assert 4*(1 << isqrt(ell)) <= 1 << m
    for D in range(10001):
        b = ceil_log2(4+D)
        v = 1+ceil_log2(b)
        assert D <= 1<<b and 1<<v <= 4*b
        for i in range(1,65):
            assert 2*max(i,2*b) >= i+2*b
    # H need not be nonempty in a known solution. Exercise its
    # multiplicity threshold on a synthetic collection of ordinary primes.
    ps = [5,11,17,23,29,41,47,53,59,71]
    assert all(factor(p)=={p:1} for p in ps)
    assert sum((p+1)%3==0 for p in ps)>threshold(3)
    print("Scale checks: 2029 blocks, D=0..10000. Synthetic H test passed.")

answers = [check_solution(n) for n in (6,60,90,87360,146361946186458562560000)]
check_sieve()
check_scales()
print("PASS. No general stopping index or absolute K bound computed.")
