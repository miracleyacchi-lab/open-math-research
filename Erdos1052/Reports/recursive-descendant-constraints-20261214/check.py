"""Exact finite certificate for an infinite-tail forest upper bound.
No unitary perfect numbers are searched. Python 3.10+, standard library.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt,prod

B=10**6
sieve=bytearray(b'\1')*(B+1); sieve[:2]=b'\0\0'
for p in range(2,isqrt(B)+1):
    if sieve[p]:sieve[p*p::p]=b'\0'*((B-p*p)//p+1)
P={p for p in range(7,B+1,6) if sieve[p]}
L=[]; below=F(0)
for h in range(1,(B+1).bit_length()+1):
    w=0
    while 2**h*5**w<=B+1:
        x=2**h*5**w
        if (h+w)%2==1:
            below+=F(2,x)
            if x-1 in P:L.append(x-1)
        w+=1
L.sort()
S=F(4,3)*F(25,24)*F(11,10)-below
T=F(B+2,B)
assert 0<S<1
scale=F(4,3)*(1+F(1,2**20))*(1+F(1,5**41))/(1-S)
@lru_cache(None)
def fac(n):
    ans=[]
    while n%2==0:n//=2
    while n%5==0:n//=5
    for d in range(3,isqrt(n)+1,2):
        while n%d==0:ans.append(d);n//=d
    if n>1:ans.append(n)
    return tuple(ans)
@lru_cache(None)
def subtree(q):
    fs=fac(q+1)
    if len(fs)!=len(set(fs)) or any(r not in P for r in fs):return None
    D={}
    for r in fs:
        sr=subtree(r)
        if sr is None or r in D:return None
        D[r]=q
        for z,w in sr:
            if z in D:return None
            D[z]=w
    return tuple(sorted(D.items()))
V={p for p in P if subtree(p) is not None}
@lru_cache(None)
def parents(p):return tuple(q for q in range(2*p-1,B+1,2*p) if q in V)
def bound(M,roots=(),forbid=(),omit=None):
    own={q:p for p,q in M.items()}; sup=M.copy()
    for q in set(M.values())|set(roots):
        sr=subtree(q)
        assert sr is not None
        for z,w in sr:
            assert z not in sup or sup[z]==w
            sup[z]=w
    assert not any(p in sup for p in roots)
    def good(q):return all(z not in roots and sup.get(z,w)==w for z,w in subtree(q))
    @lru_cache(None)
    def U(p):
        if p in roots:return F(p+1,p)
        if p in M:return F(p+1,p)*U(M[p])
        b=T
        for q in parents(p):
            if (p,q) in forbid or q in own and own[q]!=p or not good(q):continue
            b=max(b,U(q))
        return F(p+1,p)*b
    return scale*prod(U(p) for p in L if p!=omit)

def up9(x):return (x.numerator*10**9+x.denominator-1)//x.denominator

def exclude(label,x):
    assert x<2,(label,up9(x))
    print(label,up9(x))

print('B',B,'primes',len(P),'recursively admissible',len(V),'candidate leaves',len(L),'S',S)
M={}
for p,q in [(7,13),(19,37),(31,61),(79,157),(199,397),(13,103),(37,73),(157,313)]:
    assert q in parents(p)
    exclude('initial edge '+str((p,q)),bound(M,forbid=((p,q),)))
    M[p]=q
for p in (7,19,31,79,127,199,499):exclude('initial leaf '+str(p),bound({},omit=p))
print('general bound',up9(bound(M)))
triple=((61,487),(499,997),(103,823))
for i in range(3):
    f=tuple(triple[j] for j in range(3) if j!=i)
    exclude('general pair '+str(f),bound(M,forbid=f))
for p,q in triple[:2]:
    exclude('313 root edge '+str((p,q)),bound(M,roots=(313,),forbid=((p,q),)))
    M[p]=q
exclude('313 root leaf 1279',bound(M,roots=(313,),omit=1279))
for p,q in [(73,1459),(127,2539),(1279,2557),(997,1993)]:
    f=((103,823),(p,q))
    exclude('313 root pair '+str(f),bound(M,roots=(313,),forbid=f))
print('remaining upper bound',up9(bound(M,roots=(313,))))
assert pow(5,2,13)==12 and pow(5,4,13)==1
assert pow(5,4,313)==312 and pow(5,8,313)==1
assert pow(2,83,499)==498 and pow(2,166,499)==1
assert pow(2,243,487)==1 and pow(5,54,487)==1
assert pow(2,166,997)==996 and pow(2,332,997)==1 and pow(5,332,997)==1
assert pow(2,639,1279)==1 and pow(5,639,1279)==1
print('PASS')
