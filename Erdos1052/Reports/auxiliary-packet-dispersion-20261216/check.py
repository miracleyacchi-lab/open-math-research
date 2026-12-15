"""Exact arithmetic regressions; not proof of the asymptotic theorem."""
from math import gcd
from sympy import divisors, factorint, cyclotomic_poly, Poly, symbols, n_order
t = symbols("t")
def aux(E, L, r):
    g = gcd(E, L)
    Ep, Lp = E//g, L//g
    d = int(r)
    for q in factorint(r):
        q = int(q)
        v = Ep
        while v % q == 0:
            d *= q
            v //= q
    return Ep, Lp, d
n_arith = 0
for E in range(1, 302, 2):
    for L in range(1, 101):
        for r in divisors(gcd(E,L)):
            Ep,Lp,d = aux(E,L,r)
            assert gcd(Ep,Lp)==1 and E%d==0 and d//gcd(d,Ep)==r
            assert all(L%q==0 for q in factorint(d))
            n_arith += 1
print("auxiliary index identities:", n_arith)
n_irred = n_mod = n_ramified = 0
cache = {}
for E in range(1, 26, 2):
    for L in range(1, 13):
        for r in divisors(gcd(E,L)):
            Ep,Lp,d = aux(E,L,r)
            f = Poly(cyclotomic_poly(2*r, t).subs(t, 2**Ep*t**Lp), t)
            assert f.is_irreducible
            n_irred += 1
            if d not in cache:
                cache[d] = [int(l) for l in factorint(2**d+1) if n_order(2,l)==2*d]
            for l in cache[d]:
                assert n_order(pow(2,Ep,l),l)==2*r
                assert int(f.eval(1)) % l == 0
                n_mod += 1
                n_ramified += (Lp%l==0)
print("irreducibility:",n_irred)
print("auxiliary residue root:",n_mod,"including residue-characteristic dividing L':",n_ramified)
assert n_ramified>0
n_run=0
for p in range(2,40):
    v=p
    for r in range(1,100):
        v=2*v-1
        assert v==2**r*(p-1)+1
        n_run+=1
print("modal run polynomial:",n_run)
print("PASS (finite arithmetic regressions only)")
