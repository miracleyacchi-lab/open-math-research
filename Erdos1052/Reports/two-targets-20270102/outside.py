"""Integer certificate. Run from this directory in Python 3.9+."""
from math import gcd, isqrt, prod
from fractions import Fraction as F
from pathlib import Path
if not __debug__:
    raise RuntimeError("Re-enable assertions")
Q = 1 << 60
SCALE = 100000


def support(B, seed):
    """Use least prime divisors to form a closed upper set, excluding 3."""
    least = [0]*(B+2)
    for d in range(2, isqrt(B+1)+1):
        if not least[d]:
            for j in range(d*d, B+2, d):
                if not least[j]:
                    least[j] = d
    ok = bytearray(B+2)
    ok[1] = ok[2] = 1
    R = []
    for n in range(3, B+1):
        q = least[n]
        if q:
            ok[n] = ok[q] & ok[n//q]
        elif n == seed or (n % 3 == 1 and ok[(n+1)//2]):
            ok[n] = 1
            R.append(n)
    return R


def terms(R, T, res):
    """All t supported by 2 and R with t even, t mod 3 = res."""
    def visit(x, start):
        t = x*(4 if x % 3 == res else 2)
        while t <= T:
            yield t
            t *= 4
        for i in range(start, len(R)):
            y = x*R[i]
            if y > T//2:
                break
            yield from visit(y, i)
    yield from visit(1, 0)


def log_up(p):
    # log(1+1/p) <= 1/p-1/(2p^2)+1/(3p^3), rounded up.
    return -((-Q*(6*p*p-3*p+2))//(6*p**3))


def forest(R, seed):
    children = {p: [] for p in R}
    roots = []
    for p in R:
        r = next((q for q in reversed(R) if (p+1) % q == 0), None)
        if r is None:
            roots.append(p)
        else:
            children[r].append(p)
    value = {}
    for q in reversed(R):
        simple = log_up(q)+max([0]+[value[p] for p in children[q] if (p+1) % (q*q)])
        power = -( -Q // (q**(2 if q == 5 else 3)))+sum(value[p] for p in children[q])
        value[q] = power if q == 5 else max(simple, power)
    return F(sum(value[p] for p in roots), Q)


def constants(seed):
    B, T, M = (2**18, 2**28, 5005) if seed == 5 else (2**15, 2**23, 35)
    V = list(map(int, Path("V%d.txt" % seed).read_text().split()))
    assert len(V) == M
    assert all((0 < v <= 2*SCALE) if gcd(i, M) == 1 else (v == 0)
               for i, v in enumerate(V))
    R = support(B, seed)
    P = F(prod(R), prod(q-1 for q in R))
    L = F(prod(R), prod(q-1 if q%3 == 1 else q+1 for q in R))
    C, Cminus = P/2 + L/6, P/2 - L/6
    w, u = [0]*M, [0]*M
    small = 0
    for t in terms(R, T, 2):
        w[t % M] += Q // t
        # Necessary primality test only. Pseudoprimes only weaken the bound.
        if t-1 > B and pow(2, t-2, t-1) == 1:
            small += -((-Q*V[(t-1) % M])//(SCALE*(t-2)))
    for t in terms(R, 65536, 1):
        u[t % M] += Q // t
    cost = F(small, Q) + 2*(1+F(2,T))*(C-F(sum(w), Q))
    deficits = [2*SCALE-v for v in V]
    def slack(weights, constant, first):
        active = [(i, x) for i, x in enumerate(weights) if x]
        return F(min((v if first else 2*SCALE)*Q
                     + sum(x*deficits[(i*j-1) % M] for j, x in active)
                     for i, v in enumerate(V) if v), Q*SCALE)-2*constant
    return len(R), cost, slack(w, C, True), slack(u, Cminus, False), forest(R, seed)



def lower_log(x):
    u = (x-1)/(x+1)
    return 2*sum(u**i/i for i in (1, 3, 5, 7, 9))


def test(seed):
    n, cost, l1, l2, lf = constants(seed)
    l = min(l1, l2)
    assert 0 < l < 2
    if seed == 5:
        b, t = F(1, 256), F(136, 1000)
        ratio = F(9, 5)
    else:
        b, t = F(1, 128), F(8, 100)
        ratio = F(3, 2) if not seed else F(45, 28)
    E = cost+F(2, 256)+(F(2, 128) if not seed else 0)
    h2 = (t+b)/2
    h3 = h2*(t+2*b)/3
    h4 = h3*(t+3*b)/4
    H = (2-l)*(h2+h3+h4/(1-t))/(1-b*b)
    gap = t*(l-H)-E
    margin = lower_log(ratio)-F(1, 256)-lf-t
    assert gap > 0 and margin > 0
    print(seed, n, *(x*10**8//1 for x in (l1, l2, E, lf, gap, margin)), flush=True)


if __name__ == '__main__':
    print("seed size lambda1 lambda2 E forest crossing_margin log_margin (last six floored after x10^8)")
    for seed in (5, 0, 19, 79, 109):
        test(seed)
    print("OK")
