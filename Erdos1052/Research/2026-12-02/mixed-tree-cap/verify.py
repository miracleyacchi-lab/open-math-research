"""Verify a finite *closed superset* by direct checks; no search depth or prime size cap.
An omitted candidate must be composite by a divisor or Fermat/strong witness.
"""
from itertools import combinations, product
from math import prod, gcd
import json
with open('certificate.json') as f:C=json.load(f)
assert C['alphabet']==[2,8,20,32] and C['leaves']==[7,19,31]
A=C['alphabet']; L=C['leaves']
S={int(k):set(map(int,v)) for k,v in C['sets'].items()}
assert set(S)==set(range(1,8))
# Independent partitions: choose a block containing the least unused index.
def parts(indices):
    if not indices:
        yield (); return
    for k in range(len(indices)):
        for B in combinations(indices[1:],k):
            block=(indices[0],)+B; mask=sum(1<<i for i in block)
            rest=tuple(i for i in indices if i not in block)
            for tail in parts(rest):yield (mask,)+tail
P={mask:list(parts(tuple(i for i in range(3) if mask>>i&1))) for mask in range(8)}
# Independent certificate of rejection: direct modular powers at each exponent.
# A true prime necessarily passes. In particular no probable-prime acceptance
# is used to eliminate any actual tree.
small=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
bases=(2,3,5,7,11,13,17,19,23,29,31,37)
def composite_witness(n):
    for r in small:
        if 1<r<n and n%r==0:return 'divisor'
    d=n-1; s=(d&-d).bit_length()-1; d>>=s
    for b in bases:
        if b>=n:continue
        if pow(b,d,n)==1:continue
        if all(pow(b,d<<j,n)!=n-1 for j in range(s)):return 'strong'
    return None
stats={'leaf_checks':0,'unary_checks':0,'merge_checks':0,'present':0,'divisor_rejections':0,'strong_rejections':0}
def check(mask,n):
    if n in S[mask]:stats['present']+=1;return
    w=composite_witness(n)
    assert w is not None,(mask,n)
    stats[w+'_rejections']+=1
for i,p in enumerate(L):
    assert p in S[1<<i];stats['leaf_checks']+=1
# The only allowed possible leaves are m-1: 1,7,19,31.
for mask in range(1,8):
    assert all(x>1 and x%2==1 and x%3==1 and x%5!=0 for x in S[mask])
    for p in S[mask]:
        for m in A:
            stats['unary_checks']+=1;check(mask,m*p-1)
    for part in P[mask]:
        if len(part)<2:continue
        for qs in product(*(S[b] for b in part)):
            v=prod(qs)
            for m in A:
                stats['merge_checks']+=1;check(mask,m*v-1)
# Distinct children/roots of actual trees have disjoint nonempty leaf sets.
# Supersets may contain additional impossible or composite states, which is safe.
pmax=max(prod(max(S[b]) for b in part) for mask in range(8) for part in P[mask])
assert pmax==int(C['Pmax'])
B=25*pmax; cap=0
while 2**(cap+1)+1<=B:cap+=1
assert cap==C['a_cap']
# Independent source exclusion: all genuine roots are candidate labels dividing n.
# Multiplying gcds (without assuming primality) covers every genuine ordinary prime.
# Use lcm of gcds, because the actual ordinary source is squarefree.
labels=set().union(*S.values());surv=[];checked=0
for a in range(2,cap+1,4):
    N=2**a+1;v=0
    while N%5==0:N//=5;v+=1
    cover=1
    for p in labels:
        g=gcd(N,p);cover=cover*g//gcd(cover,g)
        if cover==N:break
    row=next(x for x in C['rows'] if x['a']==a)
    assert N//cover==int(row['uncovered']) if v<=2 else True
    ok=v<=2 and cover==N
    assert ok==row['possible']
    if ok:surv.append(a)
    checked+=1
assert surv==C['surviving_a']==[2,6]
result={'status':'PASS','closure':stats,'states_by_mask':{str(k):len(v) for k,v in S.items()},'Pmax':str(pmax),'a_cap':cap,'source_rows_checked':checked,'surviving_a':surv,'scope':'3-free D2 with multipliers in {2,8,20,32}; arbitrary complete D5. No general H2 proof.'}
with open('independent.json','w') as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps(result,indent=2,sort_keys=True))
