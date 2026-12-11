#!/usr/bin/env python3
"""Necessary odd five-source leaf-only packet conditions, exact prime census.
This is not a search for unitary perfect numbers."""
from math import isqrt,lcm
from collections import Counter
import sys
LIMIT=200_000

def sieve(n):
    a=list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if a[p]==p:
            for x in range(p*p,n+1,p):
                if a[x]==x:a[x]=p
    return a

def trial(n):
    r=[];p=2
    while p*p<=n:
        if n%p==0:
            r.append(p)
            while n%p==0:n//=p
        p+=1 if p==2 else 2
    if n>1:r.append(n)
    return r

def v2(n):return (n&-n).bit_length()-1

def main(ind=False):
    spf=sieve(LIMIT)
    def factors(n):
        if ind:return trial(n)
        r=[]
        while n>1:
            p=spf[n];r.append(p)
            while n%p==0:n//=p
        return r
    def order(a,q):
        d=q-1
        for p in factors(d):
            while d%p==0 and pow(a,d//p,q)==1:d//=p
        assert pow(a,d,q)==1
        assert all(pow(a,d//p,q)!=1 for p in factors(d))
        return d
    c=Counter()
    for q in range(7,LIMIT+1,6):
        if (trial(q)!=[q] if ind else spf[q]!=q):continue
        c['primes']+=1
        d2=order(2,q);d5=order(5,q)
        if v2(d2)>1:continue
        c['pure_order']+=1
        if v2(q-1)<2+max(1,v2(d5)):continue
        c['dyadic']+=1
        if 2*lcm(2,d5)**2>=q:continue
        c['size']+=1
        print('unexcluded',q,d2,d5)
    print(dict(sorted(c.items())))
    assert c['size']==0
    print('PASS: no prime q=1 mod 6 in [7,200000] satisfies all leaf-only necessities')
if __name__=='__main__':main('--trial' in sys.argv)
