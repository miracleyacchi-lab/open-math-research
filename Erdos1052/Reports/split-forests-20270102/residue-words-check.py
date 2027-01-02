from math import gcd, lcm
from sympy import n_order

assert 1381**17 < 2**8 * 1000**17
for G in range(3, 5000, 2):
    k = G.bit_length()
    e = G - 2**(k-1)
    ell = 2
    while 2**ell * e <= G:
        ell += 1
    P = 2**ell - 1
    g = gcd(P, G)
    T = int(n_order(2, G))
    d = int(n_order(2, g)) if g > 1 else 1
    L = g * lcm(T, ell)
    assert L*d <= g*T*ell and pow(2, L, G*P) == 1

def signed_factor(m, sign):
    return 2**m + sign * 2**((m+1)//2) + 1

for m in range(29, 500, 2):
    if m % 5 == 0:
        continue
    for sign in (-1, 1):
        Z = signed_factor(m, sign)
        for G in (1, 5):
            valid = Z % G == 0 and (Z//G) % 3 == 1 and (Z//G) % 5 != 0
            assert valid == ((m%8, sign, G) in {(1,-1,1),(1,1,5),(3,1,1),(3,-1,5)})
for q in (29, 31, 37, 41):
    for d in (q, 43, 47, 53):
        chi = 1 if q%8 in (1, 7) else -1
        for sign in (-1, 1):
            Z = signed_factor(q*d, sign)
            Y = signed_factor(d, sign*chi)
            assert Z % Y == 0 and min(Y, Z//Y) > 2**(d-1)
print("All checks passed")
