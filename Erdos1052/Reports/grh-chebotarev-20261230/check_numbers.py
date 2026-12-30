"""Independent arithmetic tests. No dependencies beyond the standard library."""
from math import isqrt, gcd, prod
from pathlib import Path
from ast import literal_eval
from chain_bounds import primitive_primes, prime_powers
if not __debug__: raise RuntimeError("assertions required")
base=Path(__file__).parent

def factors(n):
    d={}
    p=2
    while p*p<=n:
        while n%p==0:
            d[p]=d.get(p,0)+1
            n//=p
        p=3 if p==2 else p+2
    if n>1:d[n]=1
    return d
def primes(n):
    f=bytearray([1])*(n+1)
    for p in range(2,isqrt(n)+1):
        if f[p]:
            f[p*p:n+1:p]=bytes((n-p*p)//p+1)
    return [q for q in range(2,n+1) if f[q]]
def is_generator(p):
    d=p-1
    for r in factors(d):
        while d%r==0 and pow(2,d//r,p)==1:
            d//=r
    return d==p-1

pr=[p for p in primes(500000) if p>2 and is_generator(p)]
assert pr==list(primitive_primes(500000))
print("generator sieve checked to 500000, count",len(pr))
table=prime_powers(200000)
for x in range(3,len(table),2):
    f=factors(x)
    assert (table[x] if table[x]>1 else None)==(min(f) if len(f)==1 else None)
print("odd prime-power table checked through 200000")

def inspect(name):
    rows=[]
    for i,line in enumerate((base/name).read_text().splitlines()):
        s,rest=line.split(' ',1)
        U,L,R,H,nodes,coarse=literal_eval(rest)
        assert int(s)==i and len(nodes)==len(coarse)==i+1
        assert R in pr and R<=500000
        M=prod(p for p in pr if p<=R)
        assert H==M.bit_length()
        j=L+1-R
        assert L>=4 and j>=1 and 2**(j+1)>=(R+1)*(H+j+2)
        # Direct rational test, with no use of rounded logs.
        assert (M+2**(L-1)*(H+2**22+2*R))*2**(U+6)<2**(L-1)*M
        assert L>=U+9 and H>=U+8 and 2**(H-U-8)>=H+2**22+2*R
        rows.append((U,L,R,H))
    assert len(rows)==12
    return rows

A=inspect("primary.log")
B=inspect("repeat.log")
assert A[:3]==B[:3] and A[6:]==B[6:]
assert [row[1]-1 for row in A]==[62,68,70,77,111,193,1134,3489,10482,33344,101441,325262]
print("two tail checks per index passed, i=1..12")
for n in (6,60,90,87360,146361946186458562560000):
    f=factors(n)
    assert prod(p**e+1 for p,e in f.items())==2*n
    K=sum(f.values())-2*len(f)+3
    blocks={p**e for p,e in f.items() if p>2}
    starts=[x for x in blocks if (x+1)//2 not in blocks]
    sizes=[]
    num,den=2**f[2]+1,2**f[2]
    for x in starts:
        y=x
        j=1
        while 2*y-1 in blocks:y=2*y-1;j+=1
        num*=2**(j-1)*(x+1)
        den*=y
        sizes.append(j)
    assert num==2*den and sum(sizes)==len(blocks)
    assert all(length<A[j][1] for j,length in enumerate(sorted(sizes)))
    print("solution",n,"K",K,"lengths",sorted(sizes))
# Tests for the Fermat-number condition. These examples do not prove it.
for k,ps in enumerate(([3],[5],[17],[257],[65537],[641,6700417],[274177,67280421310721])):
    assert prod(ps)==2**(2**k)+1 and all(factors(p)=={p:1} for p in ps)
for a in range(2,55,2):
    F=2**(a&-a)+1
    D=factors(2**a+1)
    R=[p**e for p,e in D.items() if p**e%3==2 and gcd(F,p*(p-1))>1]
    assert R
    if a==10:assert R==[41]
print("Fermat checks passed through index 6 and all even exponents through 54")
