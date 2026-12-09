from fractions import Fraction as F
from functools import lru_cache
from math import prod,isqrt

# A necessary primality test, NOT a certificate for retained labels.
# Every prime passes; a failed strong Fermat test certifies compositeness.
@lru_cache(None)
def possible(n):
    if n<2:return False
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n==a:return True
        if n%a==0:return False
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,3,5,7,11,13,17):
        x=pow(a,d,n)
        if x in (1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True

M=10**7
V=lambda p:F(p+1,p-1)
@lru_cache(None)
def U(p,d,restricted=False,ban=0):
    if d==0:return V(p)
    # All multipliers >=62 bounded by the tail at 62p-1.
    options=[F(1),V(62*p-1)]
    for m in range(2,62,6):
        q=m*p-1
        if q==ban:continue
        if restricted and (((q+1)%7==0 and q!=13) or ((q+1)%19==0 and q!=37) or (q+1)%11==0):continue
        if possible(q):options.append(U(q,d-1,restricted,ban))
    return F(p+1,p)*max(options)
leaves=[]
for h in range(1,M.bit_length()+1):
    w=0
    while 2**h*5**w<=M+1:
        p=2**h*5**w-1
        if p>5 and p%3==1 and possible(p):leaves.append((p,h,w))
        w+=1
assert 5**10<=M+1<5**11
T=4*(F(22,M+1)+F(1,4*5**10))
Tp=F(8,M+1)
assert 0<T<1 and 0<Tp<1

def factor(p,d,restricted=False,ban=0):
    return U(p,d,restricted,ban) if p<2000 else V(p)
def allbound(d,restricted=False,ban=0,missing_leaf=0):
    return prod(factor(p,d,restricted,ban) for p,h,w in leaves if p!=missing_leaf)/(1-T)
A=allbound(2)
assert A<F(155,100)
low=F(3,2)/(1+F(1,2**14))/(1+F(1,5**7))/V(65537)
assert F(149984,100000)<low
assert F(2)/(1+F(1,2**14))/(1+F(1,5**7))>A
for p in (13,37):assert allbound(2,ban=p)<low
for p in (7,31,127):assert allbound(6,True,missing_leaf=p)<low
pure=prod(factor(p,6,True) for p,h,w in leaves if w==0)/(1-Tp)
# Allow five high leaves as dummy options; no number-of-pure-leaves bound.
mixed=sorted([(factor(p,6,True),p) for p,h,w in leaves if w]+[(V(M+1),M+1)]*5,reverse=True)
B5=pure*prod(x for x,p in mixed[:5])
assert B5<F(149984,100000)<low
# Actual local forest countermodel to an unconditional <3/2 path-product cap.
# These are not source roots for any claimed solution; exact plus-source and budgets NOT enforced.
paths=[[7,13,103,823,41149,329191],[19,37,73,1459,2917],[31,61,487,9739,19477,38953],[79,157,313,2503,20023,160183],[127,2539,5077,2538499],[199,397,12703,635149,5081191],[499,997,1993],[1249,24979,49957,2497849],[1279,2557,5113,40903,3272239],[1999,15991,31981,255847],[4999],[5119],[8191,16381,327619,2620951],[12799,639949],[20479,409579,819157],[31249,62497,1249939,9999511],[49999,999979,1999957],[51199,102397,204793],[79999,3999949],[81919,655351,5242807],[131071,4194271],[199999],[524287,1048573],[799999]]
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def smooth(n):
    if n<=0:return False
    for q in (2,5):
        while n%q==0:n//=q
    return n==1
P=[p for path in paths for p in path]
assert len(P)==len(set(P))==80
for path in paths:
    assert smooth(path[0]+1)
    for p in path:assert p%3==1 and prime(p)
    for p,q in zip(path,path[1:]):assert (q+1)%p==0 and smooth((q+1)//p)
J=prod(F(p+1,p) for p in P)
assert F(3,2)<J<F(1503,1000)
# Rational control for universal harmonic mass bound in Part B/C.
# If min repeated prime B>=2, log(2/L)>=2^-36; 2^-a + repeat mass + internal charge <=17/(6(B-1)).
# At B>=1+ceil(17*2^38/12), the correction to half-gap is <=2^-38.
B=1+(17*2**38+11)//12
assert F(17,12*(B-1))<=F(1,2**38)

def up(x):return -(-x.numerator*10**9//x.denominator)
def down(x):return x.numerator*10**9//x.denominator
print('possible leaf labels',len(leaves))
print('coarse all upper',up(A))
print('absence upper',[(p,up(allbound(2,ban=p))) for p in (13,37)])
print('missing pure leaf upper',[(p,up(allbound(6,True,missing_leaf=p))) for p in (7,31,127)])
print('pure upper',up(pure),'mixed top5',[p for _,p in mixed[:5]])
print('B5 upper',up(B5),'target lower',down(low))
print('fixture labels',len(P),'local forest abundance lower',down(J))
print('harmonic mass threshold',B)
print('PASS; exact rational arithmetic; no claim of primality for retained bound candidates or H2 witnesses')
