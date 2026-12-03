#!/usr/bin/env python3
"""Independent reverse-prime enumeration and exact integer checks."""
from math import isqrt,prod
import json
K=50000
limit=2*5**4*K
sieve=bytearray(b'\1')*(limit+2)
sieve[0:2]=b'\0\0'
for i in range(2,isqrt(limit+1)+1):
    if sieve[i]:sieve[i*i:limit+2:i]=b'\0'*((limit+1-i*i)//i+1)
small=[i for i in range(2,isqrt(limit+1)+1) if sieve[i]]
def fs(n):
    out=[]
    for q in small:
        if q*q>n:break
        while n%q==0:out.append(q);n//=q
    if n>1:out.append(n)
    return out

def descendants(p,ban):
    # Recursive complete subtrees, independently reject sibling intersections.
    if p in ban:return None
    kids=[x for x in fs(p+1) if x not in (2,5)]
    if len(kids)!=len(set(kids)):return None
    out={p}
    for q in kids:
        sub=descendants(q,ban)
        if sub is None or out&sub:return None
        out|=sub
    return out

rows={}
for b in (2,4):
    base={13,7} if b==2 else {313,157,79}
    ban=base; out=[]
    for p in range(2*b+1,2*5**b*K,2*b):
        if p%3!=1 or not sieve[p]:continue
        m=(p+1)//2;w=0
        while m%5==0:w+=1;m//=5
        C=m
        if w>b or not 1<C<=K:continue
        factors=fs(C)
        if set(factors)&(base|{2,3,5}) or len(set(factors))!=len(factors):continue
        # Recover exact order by enumerating all divisors of p-1 and testing.
        div=[1]
        for q in fs(p-1):div=sorted(set(div+[q*v for v in div]))
        o=next(v for v in div if pow(5,v,p)==1)
        if o%(2*b):continue
        q=o//(2*b)
        if q in (2,3,5,7,11497,18013,11071) or not sieve[q]:continue
        tree=descendants(p,ban)
        if tree is not None:out.append([C,w,p,q,sorted(tree)])
    rows[str(b)]=sorted(out)
primary=json.load(open('audit.json'))
assert rows==primary['rows']
# Independent exact order checks of the exceptional candidate p=1249.
p=1249
assert sieve[p]
o=next(v for v in range(1,p) if pow(5,v,p)==1)
assert o==624 and o%32==16
# Verify the candidate d-congruence and unique delta using integer intervals.
for x in primary['actual_packet_arithmetic_examples']:
    b,d,s,D,delta=x['b'],x['d'],x['s'],x['D'],x['delta']
    C=prod(x['roots']);W=0
    for p in x['roots']:
        assert pow(5,b*d,p)==p-1
        assert all(pow(5,2*b*d//q,p)!=1 for q in set(fs(2*b*d)))
        w=0;u=p+1
        while u%5==0:w+=1;u//=5
        W+=w
    assert W==x['W']
    assert pow(5,delta,d)==D%d
    v=1;w=0;possible=[]
    while 9*v<=10*2**s*D:
        if 20*v>9*2**s*D:possible.append(w)
        v*=5;w+=1
    assert possible==[delta]
print(json.dumps(dict(independent_rows=rows,rows_identical=True,exceptional_1249_order=o,packet_examples=len(primary['actual_packet_arithmetic_examples'])),sort_keys=True,indent=2))
