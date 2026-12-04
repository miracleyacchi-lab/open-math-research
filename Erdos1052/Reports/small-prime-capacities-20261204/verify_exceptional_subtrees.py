"""Exact local certificates for the compressed subtree of the exceptional root."""
from functools import lru_cache
from math import prod

KNOWN = {
    6: {2:1, 3:1},
    60: {2:2, 3:1, 5:1},
    90: {2:1, 3:2, 5:1},
    87360: {2:6, 3:1, 5:1, 7:1, 13:1},
    146361946186458562560000: {
        2:18, 3:1, 5:4, 7:1, 11:1, 13:1, 19:1, 37:1, 79:1, 109:1, 157:1, 313:1},
}


@lru_cache(maxsize=None)
def factors(n):
    assert n > 0
    bag = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            bag[d] = bag.get(d,0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        bag[n] = 1
    return bag


def verify_trees(N, f):
    assert prod(p**v for p,v in f.items()) == N
    assert prod(p**v+1 for p,v in f.items()) == 2*N
    hubs = {2,5} | {p for p,e in f.items() if e > 1}
    ordinary = set(f) - hubs
    def encode(p):
        length = 0
        while True:
            row = factors(p+1)
            child = [r for r in row if r not in hubs]
            assert all(r in ordinary and row[r] == 1 for r in child)
            if len(child) != 1 or p+1 != 2*child[0]:
                break
            length += 1
            p = child[0]
        anchor_factors = tuple((r,v) for r,v in row.items() if r in hubs)
        return (length, anchor_factors, tuple(encode(r) for r in sorted(child)))
    def decode(tree):
        length, hub_factors, children = tree
        z = prod(r**v for r,v in hub_factors) * prod(map(decode,children)) - 1
        return 1 + 2**length * (z-1)
    for p in ordinary:
        assert p == decode(encode(p))
    return len(ordinary)


def rank_one(tmax):
    smooth = []
    pow2 = 1
    while pow2 <= tmax:
        t = pow2
        while t <= tmax:
            smooth.append(t)
            t *= 5
        pow2 *= 2
    candidates = []
    prime_runs = []
    genuine = []
    for t in sorted(smooth):
        v = 10*t*t-1
        for q in factors(v):
            if q <= 5 or q*q <= v:
                continue
            for L in (1,2):
                numerator = 2**(L-1)*v
                k, rem = divmod(numerator,3*q)
                if rem or k <= 0 or 3*k >= q-2:
                    continue
                assert (k & -k) == 2**(L-1)
                z = 20*t*t-1
                run = [1+2**j*(z-1) for j in range(L+1)]
                p = run[-1]
                assert p == 1+12*k*q
                assert (1+8*(z-1)) % 5 == 0
                candidates.append((q,k,t,L))
                if all(factors(r)=={r:1} for r in run):
                    prime_runs.append((q,k,t,L))
                    if pow(4,q,p)==p-1:
                        genuine.append((q,k,t,L))
    return len(smooth),candidates,prime_runs,genuine


if __name__ == '__main__':
    for n,f in KNOWN.items():
        print('known',n,'decoded ordinary subtrees', verify_trees(n,f))
    n, candidates, prime_runs, genuine = rank_one(100000)
    print('2,5-smooth t <= 100000:', n)
    print('near-quadratic arithmetic packets', len(candidates), 'all-prime runs',len(prime_runs))
    print('also exact order 4q:', genuine)
    print('exceptional q residue among arithmetic packets:',
          [r for r in candidates if r[0]%5000 in (67,3649)])
    def F(T):
        return T*T+6*T+53
    assert [F(T) for T in (3,-3,7,-7)] == [80,44,144,60]
    assert pow(2,2500,3125)==1
    for q0 in (67,3649):
        for stride in range(25):
            q = q0+5000*stride
            chi = 1 if q%8==1 else -1
            y = chi*pow(2,(q-1)//2,3125)
            N = 2*y*y-2*y+1
            assert (2*y*y+2*y+1+5) % 3125 == 0
            assert F(N) % 3125 == 0
            if q0==3649:
                assert N%5 == 1
            else:
                assert N%125 == 113
                for L,sign,expected in [(1,-1,6),(2,1,8)]:
                    assert [h for h in range(20) if
                            (N-sign*(5*2**(h+L)-2**(L+1)+1))%125==0] == [expected]
    assert (5*2**6-1)%11==0 and pow(2,20,11)==1
    print('signed packet F, period, 50 checked indices, unique dyadic classes h=6 or 8 modulo 20, and divisor 11 passed')
    Qprimes = (3,5,7,11,13,17,19,23,29,31)
    modulus = prod(Qprimes)
    for q in (67,13649):
        assert factors(q)=={q:1}
        for depth in (1,4,10):
            k = (2**depth)*modulus
            labels = [1+12*k*q//2**j for j in range(depth+1)]
            assert all(all(p % r == 1 for r in Qprimes) for p in labels)
            assert all(p+1==2*c for p,c in zip(labels,labels[1:]))
    print('CRT local-prefix tests for Q=31 at both residues and depths 1,4,10 passed')
