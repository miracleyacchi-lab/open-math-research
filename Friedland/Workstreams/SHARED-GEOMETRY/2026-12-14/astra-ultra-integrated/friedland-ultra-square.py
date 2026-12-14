"""Exact arithmetic regression for the directed-mark e=1 theorem.
Standard Python 3 only. No rank, Lean or upstream acceptance is tested here.
"""
from collections import Counter


def ceildiv(a, b):
    return -(-a // b)


def check(h, k, q):
    a = 2*h+1
    u, d, y = a-k, 4*k-a, h*h-k
    x = y-2*(h-1)
    N = k*x+u*y
    assert x > 0 and q*d >= N
    if 3*k <= a:
        return 'prior-small'
    if k <= h:
        if q*k >= u*y:
            return 'prior-paired'
        c, b = a-2*k, 3*k-a
        assert q >= y and b >= c and k*N-d*u*y == c*c*y-2*k*k*(h-1) < 0
        D = u*y-q*k
        lo, rem = divmod(D,u)
        for doubles in {lo, lo+bool(rem)}:
            holes = q-y+doubles
            assert 0 <= holes <= q-doubles
        assert u*(q-y+lo)+rem == q*c
        assert 0 < ceildiv(D,q) <= c <= b and b*q-D >= k*x
        return 'doubled'
    Q, w = ceildiv(N,d), 2*k-a
    assert Q <= q and a+2*w == d and u+w == k
    if not u:
        assert Q*3 >= x
        return 'cycle'
    if w == 1:
        assert Q == x+2 and (y-x-4) == 2*(h-3) and h*(h-3) <= x
        return 'two-corrective'
    assert x-Q >= 4 and y <= 5*(Q-1)
    correction = (x-Q) % 2
    z = Q-correction
    if not correction:
        histogram = [(k,x,0),(u,y,0)]
    else:
        # Concentrate all mixed pairs on unmarked endpoints, double-marked
        # pairs on either endpoint, and leave one marked singleton.
        j = (w-1)//2
        histogram = [(u-1,y,2), (1,y,4), (j,x,6), (j+u,x,0), (1,x,1)]
        assert sum(n*C for n,_,C in histogram) == d
        assert (Q*d-N)%2 == 1 and x-Q >= 5
    assert sum(n for n,_,_ in histogram) == a
    assert sum(n*m for n,m,_ in histogram) == N
    used = 0
    for n,m,C in histogram:
        need = ceildiv(m-z-C,2)
        assert n >= 0 and 0 <= need <= 2*z and z+2*need+C >= m
        used += n*need
    assert used <= z*w <= 2*z*a
    assert used*2 == N-z*a-correction*d+correction
    return 'odd-corrective' if correction else 'basic'


def run(stop=256):
    counts = Counter()
    for h in range(7,stop+1):
        a = 2*h+1
        for k in range(a//4+1,a+1):
            d = 4*k-a
            N = a*(h*h-k)-2*k*(h-1)
            q = ceildiv(N,d)
            for t in (q,q+1):
                counts[check(h,k,t)] += 1
                m = h+2*t
                assert (a*t+k)*(a+2*m-2)-a*m*m == t*d-N
        # First same-parity width at the stated cutoff.
        m = max(a,ceildiv((a-2)*(a-5),6))
        m += (h-m)%2
        for M in (m,m+2):
            q = (M-h)//2
            R = ceildiv(a*M*M,a+2*M-2)
            k = R-a*q
            assert a < 4*k <= 4*a and (M-h)%2 == 0
            assert k == ceildiv(a*(a+2*M-2)+a*(a-2)**2,4*(a+2*M-2))
            check(h,k,q)
    assert len(counts) == 7
    print('arithmetic cases', sum(counts.values()), sorted(counts.items()),
          'threshold widths', 2*(stop-6))


if __name__ == '__main__':
    run()

