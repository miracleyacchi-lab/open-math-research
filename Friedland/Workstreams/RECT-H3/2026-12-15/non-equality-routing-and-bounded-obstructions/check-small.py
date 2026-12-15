from fractions import Fraction as F
from math import comb

def M(n, t):
    if t == 0:
        return 0
    assert n >= 2
    s = n - 1
    while comb(s+1, n-1) <= t:
        s += 1
    return comb(s+1, n-1) + M(n-1, t-comb(s, n-1))

survivors = set()
for k in (4, 5, 6):
    K = k*(k+1)//2
    lam = F(2*k+1, 3)
    for ex in (0, 1):
        delta = ex*(K-k-1)
        D = K if ex else K-k+1
        B = lambda a,b: K*(a+b-lam)-delta*(a+b-2*k-2)
        a, b = k+1, K+1
        assert k*a*b-B(a,b) > D*(a+b-2-lam)
        for diagonal in (0, 1):
            vals = []
            for z in range(4):
                b = K+1+z
                a = b if diagonal else k+1
                vals.append(6*(2*k*a*b*(b+1) -
                               (a+2*b-1)*(B(a,b)+(b+1-lam)*D)))
            assert vals[0] > 0
            while vals:
                assert vals[0] >= 0
                vals = [v-u for u,v in zip(vals,vals[1:])]
        for a in range(k+1, K+1):
            for b in range(a, K+1):
                L = a+b-2
                for c in range(b+1, L):
                    r = (a*b*c + L+c-1)//(L+c)
                    for d in range(max(6,k+2), min(c,D)+1):
                        gap = (2*k*r + max(1,c*d-r*k) - B(a,b)
                               - (c-lam)*d + F(d*(K-d),3*(k+3)))
                        if gap <= 0:
                            survivors.add((k,a,b,c,d))
                            if k == 4:
                                assert gap == 0
assert survivors == {(4,5,5,7,7), (5,6,7,10,10)}
assert max(192-M(6,i)-M(6,32-i) for i in range(6,27)) == 100
print('bounded small-constant assertions passed')
