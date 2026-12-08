"""Independent initial leaf-partition enumeration and breadth-first extension.
Uses trial division for vertices, conservative Fermat compositeness tests for caps.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod
from functools import cache
import hashlib,json
L=Q(2)-Q(1,2**35)
# independent sieve, and exact trial division at all actual vertices
N=2**18
flags=[True]*(N+1);flags[0]=flags[1]=False
for d in range(2,isqrt(N)+1):
    if flags[d]:
        for j in range(d*d,N+1,d):flags[j]=False
primes=tuple(i for i in range(2,N+1) if flags[i])
@cache
def prime(n):
    if n<=N:return n>=2 and flags[n]
    assert n<=N*N
    return all(n%p for p in primes if p<=isqrt(n))

def could(n):
    if n<=N:return prime(n)
    # A prime passes all these tests. Pseudoprimes only weaken the cap.
    if any(n%p==0 for p in primes[:100]):return False
    return all(pow(b,n-1,n)==1 for b in (2,3,5,7,11,13,17,19,23,29,31,37))

def factorodd(n):
    while n%2==0:n//=2
    ans=[]
    for p in primes[1:]:
        if p*p>n:break
        while n%p==0:ans.append(p);n//=p
    if n>1:ans.append(n)
    return tuple(ans)

def subsets(R):
    return [tuple(R[i] for i in range(len(R)) if (m>>i)&1) for m in range(1<<len(R))]

def roots(S):return tuple(sorted(S-set(q for p in S for q in factorodd(p+1))))

def ab(S):return Q(prod(p+1 for p in S),prod(S))

@cache
def upper(R,m):
    B=1<<m
    # Enumerate only first high vertices with no high child. If a high
    # child occurs, its product gives the initial conservative lower bound.
    bounds={r:2*r*(B+1)-1 for r in R}
    for J in subsets(R):
        if not J:continue
        A=prod(J)
        for h in range(1,2*m+3):
            x=(A<<h)-1
            if x<=B:continue
            if all(x>=bounds[r] for r in J):break
            if could(x):
                for r in J:bounds[r]=min(bounds[r],x)
                break
        # h>2m+2 means x>2B^2+2B, above every initial bound.
    z=Q(0)
    for h in range(m+1,m+13,2):
        if prime(h) and could((1<<h)-1):z+=Q(2,(1<<h)-2)
    z+=Q(16,3*(1<<(m+13)))
    return Q(prod(x+1 for x in bounds.values()),prod(x-1 for x in bounds.values()))/(1-z)

def retain(S,m):
    f=ab(S)
    if f>=2:return False
    R=roots(S)
    if f<L*(1-Q(2*len(R)+4,1<<m)):return False
    return f*upper(R,m)>=L

def partitions(mask):
    if mask==0:
        yield ();return
    bit=mask&-mask; rest=mask^bit;s=rest
    while True:
        for P in partitions(rest^s):yield (s|bit,)+P
        if s==0:break
        s=(s-1)&rest

def initial():
    T={}; masks={};leaf=[]
    for p in primes[1:]:
        if p>65536:break
        ch=factorodd(p+1)
        if len(set(ch))!=len(ch) or any(q not in T for q in ch):continue
        if not ch:
            masks[p]=1<<len(leaf);leaf.append(p);T[p]=frozenset([p]);continue
        M=0
        for q in ch:
            if M&masks[q]:break
            M|=masks[q]
        else:masks[p]=M;T[p]=frozenset([p]).union(*(T[q] for q in ch))
    groups={}
    for p,mask in masks.items():groups.setdefault(mask,[]).append(T[p])
    out=[];count=0
    for mask in range(1<<len(leaf)):
        for P in partitions(mask):
            if any(j not in groups for j in P):continue
            for components in product(*(groups[j] for j in P)):
                S=frozenset().union(*components)
                if ab(S)>=2:continue
                count+=1
                if retain(S,16):out.append(S)
    assert len(out)==len(set(out))
    return out,len(T),count

def extend(P,m):
    B=1<<m; lower=1<<(m-4); queue=[(S,lower) for S in P]; out=[];count=0
    while queue:
        S,b=queue.pop(0); count+=1
        if ab(S)>=2:continue
        if retain(S,m):out.append(S)
        R=roots(S)
        products=[prod(J) for J in subsets(R)]
        for h in range(1,m+1):
            for A in products:
                x=(A<<h)-1
                if b<x<=B and prime(x):queue.append((S|{x},x))
    assert len(out)==len(set(out))
    return out,count

def fingerprint(P):return hashlib.sha256(json.dumps(sorted(sorted(S) for S in P),separators=(',',':')).encode()).hexdigest()
if __name__=='__main__':
    P,T,count=initial(); rows=[dict(m=16,trees=T,states=count,survivors=len(P),survivor_sha256=fingerprint(P))]
    for m in range(20,37,4):
        P,count=extend(P,m);rows.append(dict(m=m,states=count,survivors=len(P),survivor_sha256=fingerprint(P)))
        if not P:break
    assert not P
    # independent cross-multiplied integer test for t=2^-41, 2^-a=2^-39
    assert ((1<<39)+1)*((1<<36)-1)*(1<<82) < 2*((1<<41)-10)*((1<<41)-1)*(1<<39)*(1<<35)
    print(json.dumps(dict(status='PASS',rows=rows),indent=2))
