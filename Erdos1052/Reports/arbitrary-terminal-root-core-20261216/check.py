from math import gcd, isqrt, prod
bad = {11:23,23:47,29:233,41:13367,43:431,47:2351,53:69431,59:179951,71:228479,73:2298041,79:2687,83:167,97:11447}
for r,q in bad.items():
    assert q % 3 == 2 and pow(2,r,q) == 1
assert pow(2,3,7)==1 and 2**7+1==3*43 and (43+1)%11==0 and (11+1)%3==0
assert pow(2,5,31)==1 and 2**31+1==3*715827883 and (715827883+1)%59==0 and (59+1)%3==0
assert pow(2,17,131071)==1 and 2883563%3==2 and pow(2,131071,2883563)==2883562
def prime_trial(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
assert all(prime_trial(n) for n in (43,11,715827883,59))
assert pow(2,7,127)==1
N=(2**127+1)//3
factors=[2,3,3,7,7,19,43,73,127,337,5419,92737,649657]
F=prod(factors)
assert (N-1)%F==0 and F*F>N
for p in set(factors):
    assert prime_trial(p)
    a=2 if p in (2,127) else 3
    assert pow(a,N-1,N)==1 and gcd(pow(a,(N-1)//p,N)-1,N)==1
for b,E,roots in [(2,18,[13,37,109]),(5,4,[313])]:
    Q=b**E+1
    for p in roots:
        M=Q//p
        assert Q%p==0
        h=0; v=p+1
        while v%b==0:
            v//=b;h+=1
        assert (M+1)%b**h==0
        d=(M+1)//b**h
        assert b**h*d-1==M
print('index exclusions:',sorted(set(bad)|{3,5,7,17}))
print('Pocklington and exact cofactor controls: PASS')
