"""Exact all-size pure forest gap certificate. Standard library only.
No probable-prime acceptance needed for actual enumerated vertices.
For upper tail, survivors of compositeness tests are treated as POSSIBLE primes.
"""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from functools import lru_cache
import json, hashlib

L=F(2)-F(1,2**35)

def sieve(n):
    a=bytearray(b'\1')*(n+1);a[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if a[p]:a[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return [i for i in range(2,n+1) if a[i]]
PR=sieve(2**18)
@lru_cache(None)
def prime(n):
    if n<2:return False
    assert n<=2**36
    for p in PR:
        if p*p>n:return True
        if n%p==0:return n==p
    return True # table contains every prime <=sqrt(n)

def possible(n):
    if n<2:return False
    for p in PR[:32]:
        if n%p==0:return n==p
    # A failed strong probable-prime test certifies compositeness.
    # A passing test is treated as a possible prime, not as proven prime.
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,3,5,7,11,13,17):
        if a>=n:continue
        x=pow(a,d,n)
        if x in (1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True

def odd_factors(n):
    n//=n&-n;out=[]
    for p in PR:
        if p*p>n:break
        if n%p==0:
            n//=p
            if n%p==0:return None
            out.append(p)
    if n>1:out.append(n)
    return out

def subsets(xs):
    for j in range(len(xs)+1):yield from combinations(xs,j)

def prod(xs):
    r=1
    for x in xs:r*=x
    return r

def factor(S):return prod(F(p+1,p) for p in S)

def frontier(S):return tuple(sorted(set(S)-{q for p in S for q in odd_factors(p+1)}))

@lru_cache(None)
def cap(R,m):
    B=2**m; C=F(1)
    for i,p in enumerate(R):
        # if a high child besides p exists, parent >= 2*p*(B+1)-1
        lb=2*p*(B+1)-1
        for xs in subsets(R[:i]+R[i+1:]):
            base=p*prod(xs);h=1
            while (base<<h)-1<=B:h+=1
            while (v:=(base<<h)-1)<lb:
                if possible(v):lb=v;break
                h+=1
        C*=F(lb+1,lb-1)
    tail=F(0)
    for h in range(m+1,m+13):
        if h%2 and prime(h) and possible(2**h-1):tail+=F(2,2**h-2)
    h=m+13
    if h%2==0:h+=1
    tail+=F(16,3*2**h)
    assert tail<1
    return C/(1-tail)

# Coarse tail factor <=1/(1-(2r+4)/B). All stages m even >=16.
def keep(f,R,m):
    B=2**m
    if f>=2:return False,False
    if f<L*(1-F(2*len(R)+4,B)):return False,False
    return True,f*cap(R,m)>=L

def initial():
    m=16; B=2**m; T={}; leaves=[]
    for p in PR:
        if p==2:continue
        if p>B:break
        ch=odd_factors(p+1)
        if ch is None or any(q not in T for q in ch):continue
        if not ch:
            leaves.append(p);T[p]=(1<<(len(leaves)-1),F(p+1,p),frozenset([p]));continue
        mask=0;f=F(p+1,p);S={p}
        for q in ch:
            t,g,vs=T[q]
            if mask&t:break
            mask|=t;f*=g;S.update(vs)
        else:T[p]=(mask,f,frozenset(S))
    by=[[(p,t,g,vs) for p,(t,g,vs) in T.items() if t&(1<<i)] for i in range(len(leaves))]
    count=rough=0;out=[]
    def rec(i,mask,f,R,S):
        nonlocal count,rough
        if f>=2:return
        if i==len(leaves):
            count+=1;a,b=keep(f,tuple(sorted(R)),m);rough+=a
            if b:out.append(S)
            return
        if mask&(1<<i):rec(i+1,mask,f,R,S);return
        rec(i+1,mask,f,R,S)
        for p,t,g,v in by[i]:
            if not mask&t and not t&((1<<i)-1):rec(i+1,mask|t,f*g,R+(p,),S|v)
    rec(0,0,F(1),(),frozenset())
    return out,dict(m=m,trees=len(T),leaves=leaves,states=count,coarse=rough,survivors=len(out))

@lru_cache(None)
def candidates(R,low,B):
    C={}
    for ch in subsets(R):
        base=prod(ch);h=1
        while (base<<h)-1<=low:h+=1
        while (p:=(base<<h)-1)<=B:
            if prime(p):C[p]=ch
            h+=1
    return sorted(C.items())

def extend(m,prefixes,oldm):
    B=2**m;oldB=2**oldm;out=[];count=rough=0
    def rec(R,S,low,f):
        nonlocal count,rough
        count+=1
        if f>=2:return
        a,b=keep(f,R,m);rough+=a
        if b:out.append(S)
        for p,ch in candidates(R,low,B):
            rec(tuple(sorted((set(R)-set(ch))|{p})),S|{p},p,f*F(p+1,p))
    for S in prefixes:rec(frontier(S),S,oldB,factor(S))
    assert len(set(out))==len(out)
    return out,dict(m=m,states=count,coarse=rough,survivors=len(out))

def fingerprint(P):
    data=json.dumps(sorted(sorted(S) for S in P),separators=(",",":"))
    return hashlib.sha256(data.encode()).hexdigest()

def main():
    P,row=initial();row["survivor_sha256"]=fingerprint(P);rows=[row]
    for m in range(20,37,4):
        P,row=extend(m,P,m-4);row["survivor_sha256"]=fingerprint(P);rows.append(row)
        if not P:break
    assert not P, 'unclosed certificate'
    # exact final general-case inequality for t <= 2^-41, a>=39
    t=F(1,2**41);x=F(1,2**39)
    assert (1+x)*L < 2*(1-10*t)*(1-t)
    print(json.dumps(dict(status='PASS',target=str(L),rows=rows,general_inequality=True),indent=2))
if __name__=='__main__':main()
