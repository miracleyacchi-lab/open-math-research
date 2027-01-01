"""Additional cases after outside.py. Constants from seed 5 are asserted anew."""
from outside import (support, terms, constants, lower_log, Q, SCALE, prod, F, Path)
from math import gcd
from three import possible

B = 1 << 18
M = 5005
R = support(B,5)
V = list(map(int,Path("V5.txt").read_text().split()))
P = F(prod(R), prod(q-1 for q in R))
J = F(prod(R), prod(q-1 if q%3 == 1 else q+1 for q in R))
C, Cm = P/2+J/6, P/2-J/6
L, L2 = F(31854,100000), F(86556,100000)
T = 1 << 31
H = 192
SMALL = tuple((t,Q//t) for t in terms(R,H,2))
SIEVE = M * prod([17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97])


def test(q):
    # All uses have q > 97.
    return gcd(q,SIEVE)==1 and pow(2,q-1,q)==1


def adjusted(q, factors):
    assert q > 97 and V[q%M]
    a = Q*V[q%M]
    for t,c in factors:
        v = V[(t*q-1)%M]
        if v and not test(t*q-1):
            a -= c*v
    assert a > 0
    return -((-a)//(SCALE*(q-1)))


def start():
    total = used = 0
    for t in terms(R,T,2):
        used += Q//t
        if t>B+1 and test(t-1):
            total += adjusted(t-1,SMALL)
    return F(total,Q) + 2*(1+F(2,T))*(C-F(used,Q))


def extra(s):
    # Extra roots t*s^j-1. A simple s can pay for only one row.
    terms2 = tuple((t,Q//t) for t in terms(R,4096,2))
    b = F(1, B)
    total = F(0)
    single = F(0)
    for j,K in enumerate([1<<20,1<<14,256,256],1):
        res = 1 if j%2 else 2
        a = s**j
        used = part = 0
        b = max(b, F(1,a*K-1))
        for t in terms(R,K,res):
            used += Q//t
            q = a*t-1
            if q <= 97:
                assert any(q%i==0 for i in range(2,q))
                continue
            if not test(q):
                continue
            b = max(b,F(1,q))
            x = adjusted(q,terms2 if t<=4096 else SMALL)
            part += x
            if j==1:
                single = max(single,F(x,Q))
        total += F(part,Q) + 2*((Cm if j%2 else C)-F(used,Q))/(a-1)
    b = max(b,F(1,2*s**5-1))
    total += 2*C * F(1,s**4*(s-1)) * F(s**5,s**5-1)
    single = max(single,F(2,s*2**20-2),2*b/(2*s-2*b))
    assert b <= F(1,98)
    return b, single, total


def check():
    n, _, l, lm, forest = constants(5)
    assert l>=L and lm>=L2 and n==1460
    base = start()
    print("base floor x1e9",base*10**9//1,flush=True)
    simple, repeated = [],[]
    for s in range(23,257,6):
        if not possible(s): continue
        b, one, many = extra(s)
        result = []
        for e, fee, ok in [(1,one,simple),(3,many,repeated)]:
            ell = L if e==1 else L-((2-L2)*s+2-L)/(s*s-1)
            u = F(166,1000)-F(1,s**e)
            g = lower_log(F(9,5))-F(1,256)-forest+F(1,25)-F(1,125)-F(1,s**e)-u
            assert g>0 and ell>0
            h2 = u*(u+b)/2
            h3 = h2*(u+2*b)/3
            h4 = h3*(u+3*b)/4
            margin = ell*u-(2-ell)*(h2+h3+h4/(1-u))/(1-b*b)-base-fee
            if margin>0: ok.append(s)
            result.append(margin*10**9//1)
        print("s simple repeated margins floor x1e9",s,*result,flush=True)
    print("excluded simple",*simple)
    print("excluded repeated",*repeated)
    assert set(s for s in range(23,257,6) if possible(s)) == set(simple)
    assert set(simple) - set(repeated) <= {23}
    print("OK")


if __name__ == '__main__':
    check()
