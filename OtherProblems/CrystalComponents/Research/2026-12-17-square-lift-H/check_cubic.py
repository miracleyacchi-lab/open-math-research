"""Check cubic transport bound on exact balanced quotient data; not a full collision scan."""
from math import gcd,isqrt
from collections import Counter
from itertools import product

MAX=20000
spf=list(range(2*MAX+1))
for p in range(2,isqrt(2*MAX)+1):
    if spf[p]==p:
        for n in range(p*p,2*MAX+1,p):
            if spf[n]==n:spf[n]=p

def addfac(n,f):
    while n>1:
        p=spf[n];n//=p;f[p]+=1

def divisors_below(f,cap):
    out=[1]
    for p,e in f.items():
        a=out[:];v=1
        for _ in range(e):
            v*=p
            if v>=cap:break
            out += [x*v for x in a if x*v<cap]
    return out

cases=Counter()
for p in range(5,MAX+1):
    k=2*p-3;N=p*k*(k+1);f=Counter()
    for x in (p,k,k+1):addfac(x,f)
    for q in divisors_below(f,p):
        if q<4:continue
        y=isqrt(1+4*(N//q))
        if y*y!=1+4*(N//q):continue
        l=(y-1)//2
        if l%2==0 or l<=k:continue
        H=gcd(k+1,l+1)//2
        a=(p-1)//H;g=gcd(a,q);c=H*g;V=a//g
        assert (p-1)==c*V and l%V==0 and c*gcd(p,q)<=H*q
        z=l//V
        assert (q*z+2*c)%V==0
        h=(q*z+2*c)//V
        B=h*z-4*c**3
        assert B*V==2*c*c+2*c*z-h and B!=0
        assert V<64*c**5 and p<65*c**6
        cases['positive' if B>0 else 'negative']+=1
print(dict(max_p=MAX,balanced_cases=sum(cases.values()),**cases,status='PASS'))
