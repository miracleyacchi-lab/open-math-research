"""Check local residue costs and exact inequalities on the five controls."""
from math import gcd, prod
from fractions import Fraction as F
from verify_mesh_capacities import R, prime_flags, val


def factors(n):
    f = {}
    d = 2
    while d*d <= n:
        if n%d == 0:
            f[d] = val(n, d)
            n //= d**f[d]
        d += 1
    if n>1:
        f[n] = 1
    return f


def cost(p, power):
    return sum(val(p**power+1,r) for r in R)


if __name__ == '__main__':
    M = prod(R)
    residues = [i for i in range(M) if gcd(i,M)==1]
    odd_zero = sum(cost(i,1)==0 for i in residues)
    unavoidable = sum(min(cost(i,1),cost(i,2))>0 for i in residues)
    assert F(odd_zero,len(residues)) == F(9,32)
    assert F(unavoidable,len(residues)) == F(5,16)
    # Enumerate the square modulus for the exact one-unit fraction.
    one_count = sum(cost(i,1)==1 for i in range(M**2) if gcd(i,M)==1)
    assert F(one_count,len(residues)*M) == F(2089,6160)
    assert 2*F(9,32)+F(2089,6160) == F(2777,3080)
    mean = F(5,8)*(1-prod(F(r-2,r-1)+F(1,5*r-1) for r in (3,7,11)))
    assert mean == F(26371,77112)
    known = (6,60,90,87360,146361946186458562560000)
    tests = 0
    for n in known:
        f = factors(n)
        cap = sum(f.get(r,0) for r in R)
        assert all(sum(val(p**t+1,r) for p,t in f.items())==f.get(r,0) for r in R)
        for x in (3,7,31,100,max(f)):
            flags = prime_flags(x)
            primes = [p for p in range(3,x+1,2) if flags[p]]
            for allowed in (1,2):
                labels = [p for p in primes if p in f and f[p]%(2*allowed)!=0]
                weights = {p:min(cost(p,2**j) for j in range(allowed)) for p in primes}
                assert sum(weights[p] for p in labels) <= cap
                for h in range(6):
                    assert h*len(labels)-sum(max(0,h-g) for g in weights.values()) <= cap
                    tests += 1
    print('CRT fractions, optimal even/odd mean and',tests,'finite capacity inequalities passed')
