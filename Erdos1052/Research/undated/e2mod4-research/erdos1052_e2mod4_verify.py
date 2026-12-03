#!/usr/bin/env python3
"""Exact verifier for the e == 2 (mod 4) branch of Erdős 1052 H2.
The dual multipliers are proposed by numerical optimization, but all
verification uses only standard-library integer and rational arithmetic.
See the accompanying proof note for the unbounded-tail argument.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt
import json
import sys

def spf_table(n):
    s = list(range(n+1))
    for i in range(2, isqrt(n)+1):
        if s[i] == i:
            for j in range(i*i, n+1, i):
                if s[j] == j:
                    s[j] = i
    return s

def factors(n, spf):
    f = {}
    while n > 1:
        p = spf[n]
        f[p] = f.get(p, 0) + 1
        n //= p
    return f

def closures(B, b, spf):
    G = {}
    for p in range(3, B+1, 2):
        if spf[p] != p or p == 5 or (p != 3 and p != b and p % 3 != 1):
            continue
        c = {p}
        for q, v in factors(p+1, spf).items():
            if q in (2, 5):
                continue
            if v != 1 or q not in G or not c.isdisjoint(G[q]):
                break
            c.update(G[q])
        else:
            G[p] = frozenset(c)
    return G

def up_round(x):
    return -(-x.numerator // x.denominator)

def log_upper_small(p):
    # Alternating series; 5 terms end in a positive term.
    return sum((Q((-1)**(i+1), i*p**i) for i in range(1,6)), Q(0))

def log_lower(x):
    # log x = 2 * atanh((x-1)/(x+1)).
    y = (x-1)/(x+1)
    assert 0 <= y < 1
    return 2*sum((y**(2*i+1)/(2*i+1) for i in range(6)), Q(0))

def smooth_tail(B):
    # 4 * sum_{h>=1,t>=0,h+t odd,2^h*5^t>B} 1/(2^h*5^t)
    total = Q(0)
    t = 0
    while 2*5**t <= B:
        h = 1
        while 2**h*5**t <= B or (h+t)%2 != 1:
            h += 1
        total += Q(16, 3*2**h*5**t)
        t += 1
    # Remaining t values: sum h first, then t in pairs.
    def all_h(j):
        return Q(2,3) if j%2 == 0 else Q(1,3)
    total += (Q(4,5**t)*all_h(t)+Q(4,5**(t+1))*all_h(t+1))*Q(25,24)
    return total

def verify_dual(B, S, entry, spf):
    b = entry["exceptional_prime"]
    source = {3,13} if b is None else {13}
    forced = {7,13} if b is None else {3,7,13,b}
    G = closures(B,b,spf)
    G = {p:c for p,c in G.items() if (c-{p}).isdisjoint(source)}
    assert len(G) == entry["eligible_count"]
    assert forced <= G.keys()
    ch = {p:{q for q in factors(p+1,spf) if q not in (2,5)} for p in G}
    assert all(qs <= G.keys() and qs.isdisjoint(source) for qs in ch.values())
    Y = {int(q):y for q,y in entry["dual"].items()}
    assert set(Y) <= G.keys()
    assert all(type(y) is int and y >= 0 for y in Y.values())
    # Because S is divisible by B, the frontier weight is exact.
    assert 2*S % B == 0
    bonus = 2*S // B
    total = 0
    for p in G:
        w = up_round(S*log_upper_small(p))
        w += bonus*(int(p not in source)-len(ch[p]))
        # Add nonnegative multipliers times x_q-sum_{p:q|p+1} x_p.
        # Then bound each remaining term by its maximum on x_p in {0,1}.
        R = w + Y.get(p,0) - sum(Y.get(q,0) for q in ch[p])
        total += R if p in forced else max(0,R)
    return Q(total,S)

def required(a,e):
    return Q(2**(a+1),2**a+1)*Q(5**e,5**e+1)

def main():
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("erdos1052_e2mod4_certificate.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    B,S = data["cutoff"],data["scale"]
    assert (B,S) == (100000,10**10)
    spf = spf_table(B+1)
    tail = smooth_tail(B)
    assert tail == Q(271369,1152000000)
    L7, L10 = log_lower(required(7,41)),log_lower(required(10,41))
    U = {}
    for v in data["certificates"]:
        b = v["exceptional_prime"]
        assert b not in U
        U[b] = verify_dual(B,S,v,spf)+tail
        print(f"exceptional_prime={b}, eligible={v['eligible_count']}, upper_log={float(U[b]):.12f}, exact={U[b]}")
    assert U[None] == Q(493005868609,720000000000)
    assert U[None] < L7
    assert U[None]+Q(1,2**21+1) < L7
    assert U[None]+Q(2,269) < L10
    # Complete enumeration of exceptional primes b<=269.
    small = []
    for b in range(7,270):
        if spf[b]!=b or b%3!=2:
            continue
        G=closures(b,b,spf)
        if b in G and G[b].isdisjoint({7,13}):
            small.append(b)
    assert small==[11,23,29,47,59,113,149,191,227,239]
    removed = [b for b in small if b in U and U[b]<L10]
    assert removed==[113,149,191,227,239]
    remaining = [b for b in small if b not in removed]
    assert remaining==[11,23,29,47,59]
    print("tail_exact=",tail)
    print(f"L7={float(L7):.12f}, L10={float(L10):.12f}")
    assert L10-U[149] > Q(4683, 100000000)
    print("exact_margin_b149 > 4683/100000000")
    print("remaining_exceptional_primes=", remaining)
    print("ERDOS1052_E2MOD4_EXACT_GLOBAL_CERTIFICATE_ACCEPTED")

if __name__ == "__main__":
    main()
