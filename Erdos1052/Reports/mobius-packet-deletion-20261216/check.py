from fractions import Fraction as F
from math import prod, isqrt
from itertools import product

def factors(n):
    p=2; out={}
    while p*p<=n:
        while n%p==0: out[p]=out.get(p,0)+1;n//=p
        p+=1
    if n>1:out[n]=1
    return out

def divisors(n):
    z=[1]
    for p,e in factors(n).items():z=[v*p**j for v in z for j in range(e+1)]
    return sorted(z)

def mu(n):
    a=factors(n)
    return 0 if any(e>1 for e in a.values()) else (-1)**len(a)

def packet(k,m):
    r=prod(factors(k)); assert r==k
    return prod((1+F(1,2**(m*s)))**mu(r//s) for s in divisors(r))

def norm(M):return F(M,1<<(M.bit_length()-1))

assert F(97,120)>F(16,21)
assert F(1,3)+F(16,15)==F(7,5)
# Leading-sign and exact rational envelopes, independent of primality.
count=0
for m in (2,3,4,5,8,16,36,64):
    x=F(1,2**m)
    for r in (1,3,5,7,11,15,21,33,35,105,165,385):
        f=packet(r,m)
        assert (f>1)==(mu(r)>0)
        assert 1-x<f<1/(1-x)
        if mu(r)<0: assert 1/f<1/(1-x)
        else:
            assert 2/f>F(3,2)
            if m>=36:assert 2/f>2-F(1,2**35)
        count+=1
print('normalization_envelopes',count)
# Exact cyclotomic factorization by dividing prior factors out of z^k+1.
count=0
for G in (2,4,8,16):
    z=2**G
    for d in range(1,100,2):
        Q={}
        for k in divisors(d):
            a=z**k+1;den=prod(v for j,v in Q.items() if k%j==0)
            assert a%den==0;Q[k]=a//den
            rad=prod(factors(k));m=G*k//rad
            deg=G*prod((p-1)*p**(e-1) for p,e in factors(k).items())
            assert F(Q[k],2**deg)==packet(rad,m)
            count+=1
        assert prod(Q.values())==z**d+1
print('packet_identities',count)
# Boundary-gap argument: a normalized integer odd charge factor lies in (1,2).
count=0
for M in range(3,1000,2):
    x=F(1,8*M)
    for D in divisors(M):
        if D==1:continue
        for j in range(1,M.bit_length()+3):
            s=F(D,2**j)
            if 1-x<s<2/(1-x):
                assert 1<s<2 and s==norm(D);count+=1
print('mixed_gap_cases',count)
# Exact no-carry identity, record-low divisors and sample 5-power records.
count=0
for X in range(2,121):
    n=norm(5**X)
    record=all(n<norm(5**w) for w in range(1,X))
    for w in range(1,X):
        z=norm(5**w)*norm(5**(X-w))
        if z==n:assert not record
        assert z in (n,2*n);count+=1
print('no_carry_splits',count)
print('5_charge_records_1_to_120',','.join(str(X) for X in range(1,121) if all(norm(5**X)<norm(5**w) for w in range(1,X))))
