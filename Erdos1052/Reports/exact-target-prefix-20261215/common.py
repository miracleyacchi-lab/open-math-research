from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

def closure_table(B,method=0):
    if method==0:
        spf=list(range(B+2))
        for p in range(2,isqrt(B+1)+1):
            if spf[p]==p:
                for j in range(p*p,B+2,p):
                    if spf[j]==j:spf[j]=p
        def prime(p):return spf[p]==p
        def factors(n):
            while n>1:
                p=spf[n];k=0
                while n%p==0:n//=p;k+=1
                yield p,k
    else:
        sieve=bytearray(b'\x01')*(B+2)
        sieve[:2]=b'\0\0'
        for p in range(2,isqrt(B+1)+1):
            if sieve[p]:sieve[p*p:B+2:p]=b'\0'*((B+1-p*p)//p+1)
        ps=[p for p in range(2,isqrt(B+1)+1) if sieve[p]]
        def prime(p):return sieve[p]
        def factors(n):
            for p in ps:
                if p*p>n:break
                if n%p==0:
                    k=0
                    while n%p==0:n//=p;k+=1
                    yield p,k
            if n>1:yield n,1
    raw={}
    for p in range(3,B+1,2):
        if p==5 or (p!=3 and p%3!=1) or not prime(p):continue
        ch=[];tree={p};ok=True
        for q,k in factors(p+1):
            if q in (2,5):continue
            if k!=1 or q not in raw or tree & raw[q][1]:ok=False;break
            ch.append(q);tree|=raw[q][1]
        if ok:raw[p]=(tuple(ch),frozenset(tree))
    return raw

@lru_cache(None)
def log_bounds(x):
    assert 1<=x<=2
    t=(x-1)/(x+1);z=t*t
    power=t;v=F(0);n=24
    for j in range(n):
        v+=2*power/(2*j+1);power*=z
    return v,v+2*power/((2*n+1)*(1-z))

