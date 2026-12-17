"""Arithmetic examples only; density and thin-support theorems are paper proofs."""
from math import gcd, isqrt, lcm, prod

def factors(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d=3 if d==2 else d+2
    if n>1: f[n]=f.get(n,0)+1
    return f

def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

def order(b,p):
    v=p-1
    for q in factors(v):
        while v%q==0 and pow(b,v//q,p)==1:v//=q
    return v

def order_independent(b,p):
    # Deliberately use direct repeated multiplication rather than group-order stripping.
    z=b%p;k=1
    while z!=1:z=z*b%p;k+=1
    return k

def oddpart(x):
    while x%2==0:x//=2
    return x

# Rows are (bases, dyadic exponent valuations, avoidance modulus, square-supply prime or 0, p).
ROWS = [((2,), (0,), 105, 3, 107), ((2,), (1,), 105, 3, 53), ((5,), (0,), 105, 3, 107), ((5,), (2,), 105, 3, 233), ((3,), (0,), 105, 7, 21559), ((3,), (2,), 105, 7, 4409), ((2, 3, 5), (0, 1, 2), 105, 0, 161017), ((2, 3, 5), (1, 2, 0), 105, 0, 3209), ((2, 5), (1, 2), 105, 0, 137), ((5,), (0,), 105, 3, 6389), ((5,), (0,), 105, 3, 11069), ((5,), (0,), 105, 3, 13229), ((5,), (1,), 105, 3, 557), ((5,), (1,), 105, 3, 809), ((5,), (1,), 105, 3, 1493), ((5,), (2,), 105, 3, 3833), ((5,), (2,), 105, 3, 5273), ((5,), (2,), 105, 3, 5417)]
ORIGINAL_FILTER_ROWS = 9

# Independent Eratosthenes sieve, in addition to trial division.
LIMIT=max(row[-1] for row in ROWS)
SIEVE=bytearray(b'\x01')*(LIMIT+1); SIEVE[:2]=b'\x00\x00'
for i in range(2,isqrt(LIMIT)+1):
    if SIEVE[i]: SIEVE[i*i::i]=b'\x00'*((LIMIT-i*i)//i+1)

def check(row):
    bs,ss,M,ell,p=row
    assert prime(p) and SIEVE[p] and p not in bs and p!=ell
    v=oddpart(p-1); fv=factors(v)
    assert prod(q**a for q,a in fv.items())==v and all(prime(q) and a==1 for q,a in fv.items())
    # Second squarefree check without factoring the odd part.
    assert all(v%(q*q) for q in range(3,isqrt(v)+1,2))
    ds=[]
    for b,s in zip(bs,ss):
        o=order(b,p); assert o==order_independent(b,p)
        d=oddpart(o); assert d>1 and gcd(d,M)==1 and o==2**(s+1)*d
        assert pow(b,2**s*d,p)==p-1
        assert all(d%(q*q) for q in range(3,isqrt(d)+1,2))
        ds.append(d)
    if ell: assert prime(ell) and ell not in bs and (p+1)%(ell*ell)==0
    D=lcm(*ds); assert gcd(D,M)==1
    assert all(pow(b,2**s*D,p)==p-1 for b,s in zip(bs,ss))
    print(bs,ss,'M=',M,'ell=',ell,'p=',p,'d=',ds,'D=',D)
    return D

if __name__=='__main__':
    for i,row in enumerate(ROWS):
        D=check(row)
        if i>=ORIGINAL_FILTER_ROWS:
            t=row[1][0]; e=2**t*D
            assert prime(D) and SIEVE[D] and e>=41 and e%8!=0
            assert e%2==0 or e%6==1
            assert all(e%(2*d)!=d for d in (5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38))
            assert all(e%l for l in (11497,18013,11071))
    print('PASS',len(ROWS),'exact rows;',len(ROWS)-ORIGINAL_FILTER_ROWS,'pass original e-only filters')
