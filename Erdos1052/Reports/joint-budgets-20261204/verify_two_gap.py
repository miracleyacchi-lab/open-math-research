"""Elementary arithmetic checks for a five-source gap of at most two."""
from math import isqrt

tags=(3,7,11,15,19,23)

def factor(n):
    d=2
    primes=[]
    while d*d<=n:
        if n%d==0:
            primes.append(d)
        while n%d==0:
            n//=d
        d+=1
    if n>1:
        primes.append(n)
    return primes

def closure(e):
    U=set(factor(5**e+1))-{2,5}
    frontier=list(U)
    while frontier:
        p=frontier.pop()
        for v in factor(p+1):
            if v not in (2,5) and v not in U:
                U.add(v)
                frontier.append(v)
    return sorted(U)

for e in (4,8):
    w=(e-2)//2
    U=closure(e)
    hits=[p for p in U if (p+1)%5**w==0 and (p+1)%5**(w+1)!=0]
    print(e, 'closure', U, 'v5=(e-2)/2', hits)
    assert hits==([79] if e==4 else [])

assert all((Q*Q+25)%13 and (Q*Q+25)%313 for Q in tags)
assert pow(5,8,32)==1
assert all((5+Q)%32 for Q in tags)
assert 50*1250**4<5**21
for e,divisor in [(16,2593),(32,641)]:
    assert all(divisor%j for j in range(2,isqrt(divisor)+1))
    assert pow(5,e,divisor)==divisor-1
    assert min(divisor,(5**e+1)//divisor)>554
    print(e, 'certified prime', divisor, 'and cofactor >554')
