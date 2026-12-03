"""Finite relaxed closure for 3-free binary forest, multipliers 2,8,20,32.
No accepted label is asserted prime. Each rejection has a rigorous witness.
"""
from collections import deque
from itertools import product
from functools import lru_cache
from math import prod, gcd
import json
A=(2,8,20,32)
LEAVES=(7,19,31)
TRIAL=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
BASES=(2,3,5,7,11,13,17,19,23,29,31,37)
def admits(n):
    if n<2:return False
    for p in TRIAL:
        if n==p:return True
        if n%p==0:return False
    d=n-1;s=0
    while not d&1:d//=2;s+=1
    for b in BASES:
        x=pow(b,d,n)
        if x in (1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True
@lru_cache(None)
def partitions(mask):
    if not mask:return ((),)
    low=mask&-mask; other=mask^low;out=[]; sub=other
    while True:
        for tail in partitions(other^sub):out.append((low|sub,)+tail)
        if not sub:break
        sub=(sub-1)&other
    return tuple(out)
D={};stats={}
for mask in range(1,1<<len(LEAVES)):
    seen=set(); queue=deque(); checked=0
    if mask.bit_count()==1:
        q=LEAVES[mask.bit_length()-1]; seen.add(q);queue.append(q)
    def insert(p):
        global checked
        checked+=1
        if p not in seen and admits(p):seen.add(p);queue.append(p)
    for part in partitions(mask):
        if len(part)<2:continue
        for xs in product(*(D[b] for b in part)):
            z=prod(xs)
            for m in A:insert(m*z-1)
    while queue:
        q=queue.popleft()
        for m in A:insert(m*q-1)
    D[mask]=sorted(seen)
    stats[str(mask)]={'states':len(seen),'checks':checked,'maximum':str(max(seen))}
    print(mask,stats[str(mask)],flush=True)
# Include every choice of unused leaf labels and every partition of used labels.
Pmax=max(prod(max(D[b]) for b in part) for mask in range(1<<len(LEAVES)) for part in partitions(mask))
# Source 2^a+1 = 5^v prod roots, v<=2 from prior K04.
cap=(25*Pmax-1).bit_length()-1
labels=sorted(set().union(*map(set,D.values())))
rows=[]
# 3-free binary forest forces a=2 mod4, independently of e: odd a has root3;
# for 4|a source is 2 mod3, has no 5, and all roots 1 mod3 is impossible.
for a in range(2,cap+1,4):
    n=2**a+1; v=0
    while n%5==0:n//=5;v+=1
    # If n is a squarefree product of allowed actual prime roots, every one
    # of those primes occurs among labels. Use gcd removal, never divide out
    # an unproved prime or reject merely on a probable primality test.
    rem=n
    for p in labels:
        rem//=gcd(rem,p)
        if rem==1:break
    rows.append({'a':a,'v5':v,'ordinary_source':str(n),'uncovered':str(rem),'possible':v<=2 and rem==1})
result={'alphabet':A,'leaves':LEAVES,'sets':{str(m):[str(x) for x in v] for m,v in D.items()},'stats':stats,'Pmax':str(Pmax),'a_cap':cap,'unique_labels':len(labels),'rows':rows,'surviving_a':[r['a'] for r in rows if r['possible']]}
with open('certificate.json','w') as f:json.dump(result,f,separators=(',',':'),sort_keys=True);f.write('\n')
summary={k:v for k,v in result.items() if k!='sets'}
with open('verification.json','w') as f:json.dump(summary,f,indent=2,sort_keys=True);f.write('\n')
print('a_cap',cap,'surviving',result['surviving_a'],flush=True)
