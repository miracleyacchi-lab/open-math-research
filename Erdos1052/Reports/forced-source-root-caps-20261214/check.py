from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, prod
from itertools import combinations

B = 100000
A = 13
E = 41
sieve = bytearray(b'\1') * (B+1)
sieve[:2] = b'\0\0'
for p in range(2, isqrt(B)+1):
    if sieve[p]:
        sieve[p*p::p] = b'\0' * ((B-p*p)//p+1)
P = {p for p in range(7,B+1,6) if sieve[p]}
leaves = []
for h in range(1,(B+1).bit_length()+1):
    w=0
    while 2**h*5**w <= B+1:
        p=2**h*5**w-1
        if p in P: leaves.append(p)
        w+=1
leaves=sorted(leaves)
S=F(0); w=0
while 2*5**w<=B+1:
    h=1
    while 2**h*5**w<=B+1 or (h+w)%2!=1: h+=1
    S += F(2,2**h*5**w)*F(4,3)
    w+=1
for j in (w,w+1):
    h=1 if j%2==0 else 2
    S += F(2,2**h*5**j)*F(4,3)*F(25,24)
assert 0<S<1
T=F(B+2,B)
source=(1+F(1,2**A))*(1+F(1,5**E))*F(4,3)/(1-S)
@lru_cache(None)
def children(p):
    return tuple(q for q in range(2*p-1,B+1,2*p) if q in P)

def bound(mandatory, forbidden=None, omitted=None, roots=()):
    owner={q:p for p,q in mandatory.items()}
    @lru_cache(None)
    def U(p):
        if p in roots: return F(p+1,p)
        if p in mandatory:
            return F(p+1,p)*U(mandatory[p])
        b=T
        for q in children(p):
            if (p,q)==forbidden or (q in owner and owner[q]!=p): continue
            if any(((q+1)//p)%r==0 for r in mandatory): continue
            b=max(b,U(q))
        return F(p+1,p)*b
    return source*prod(U(p) for p in leaves if p!=omitted)

def up6(x): return (x.numerator*10**6+x.denominator-1)//x.denominator
print('B, A, E',B,A,E)
print('leaves',leaves)
print('tail',S)
print('baseline',up6(bound({})))
assert bound({})*F(3,4)<2
large=F(B+2,B)
for p in (7,19,31,79,127,199,499):
    b=bound({},omitted=p); assert b*large<2; print('leaf',p,up6(b))
M={}
for p,q in ((7,13),(19,37),(31,61),(79,157),(199,397),(13,103),(37,73),(157,313)):
    assert p in P and q in children(p)
    b=bound(M,forbidden=(p,q)); assert b*large<2; print('edge',p,q,up6(b)); M[p]=q
print('remaining upper bound',up6(bound(M)))
for p,k,l in [(13,6,2),(157,26,78),(37,18,18)]:
    assert pow(2,k,p)==p-1 and pow(2,2*k,p)==1
    assert pow(5,l,p)==p-1 and pow(5,2*l,p)==1
root_map={13:7,37:19,157:79}
for k in range(1,4):
    for roots in combinations(root_map,k):
        c=bound({root_map[q]:q for q in roots},roots=roots)
        assert c<2
        b=(2+c)/(2-c); limit=b.numerator//b.denominator
        print('roots',roots,'cap',up6(c),'supplier <=',limit)
        if roots==(13,):
            assert limit==236
            opts=[p for p in range(7,limit+1) if sieve[p] and p%3==2 and (p+1)%9]
            assert opts==[11,23,29,41,47,59,83,101,113,131,137,149,167,173,191,227]
            print('supplier13',opts)
print('PASS')
