# Extending the $d\le c$ exclusion to $4\le k\le6$

This is only a small-constant verification in [the saturation and gain inequalities](BOUNDED_GAIN.md); no tangent witnesses or new hypotheses are required. Assume $p\ge6$ and $d\le c$. The earlier Macaulay argument gives $d=p\ge k+2$ (also for $p=c$, as then necessarily $d=c$). We have already proved $c<L$ for all bounded cases.

For $k=4,5,6$ and $b\ge K+1$, the same endpoint test as in the saturation note applies directly: $D\le K<b+1$ so there is no interior corner. The lower bound on $T_*$ is strictly larger than $D$ at $b'=K+1$ and stays so thereafter, both in the ordinary and exceptional support cases, by substitution into the increasing bounds of §4. At $b+1$ the positive denominator times the difference is the polynomial
$$
 6\{2kab(b+1)-(a+2b-1)[B+(b+1-\lambda)D]\}.
$$
It suffices by concavity of the rational difference in $a$ to check $a=k+1$ and $a=b$. The polynomial in $z=b-K-1$ has nonnegative coefficients and positive constant for both, in both support cases. The exact reproduction below checks these coefficients via forward differences (nonnegative forward differences are enough for integer $z\ge0$).

Thus only $b\le K$ is needed for these three constants. Evaluate (10) with $\nu\ge\max(1,cd-rk)$. The only nonpositive gaps are $(k,a,b,c,d)=(4,5,5,7,7)$ and $(5,6,7,10,10)$. In the first format use the stronger single-group gain $d(K-d)/(3k)$, strictly larger than the weaker gain at the zero gap. In the second format $n=6$ and there are exactly two groups of total size $ab-d=32$, each at least $6$ since the single free left coordinate has $u_1=k$. The largest possible value of $6\cdot32-M(6,i)-M(6,32-i)$ for $6\le i\le26$ is $100$; then (1) and (2) give $2kr+\nu\le cd+100=200$, impossible as $r=20$.

Exact reproduction (Python 3, standard library):

~~~python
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
~~~

This proves the same conclusion in the low constants: for any $p\ge6$ a bounded generic obstruction must have $p=c<d$.
