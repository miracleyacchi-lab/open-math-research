from math import gcd
from sympy import n_order, primerange

assert [q for q in primerange(3,4097) if pow(2,q-1,q*q)==1] == [1093,3511]
for G in range(3,5000,2):
    k = G.bit_length()
    E = G - (1 << (k-1))
    j = 1
    while (2*E << j) <= G:
        j += 1
    ell = j+1
    P = (1 << ell)-1
    g = gcd(P,G)
    a = (k-1) % ell
    assert (2**a+E)%g == 0 and (1+E*2**(ell-a))%g == 0
    assert g*g <= 9*G
    T = int(n_order(2,G))
    assert pow(2,T*ell*g,G*P) == 1
    assert ((1 << (k+j))//G)+1 == P
print("2499 denominators and all odd primes up to 4096 passed")
