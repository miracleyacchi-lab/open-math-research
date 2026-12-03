"""Independent checks: pure gap by explicit closure sets and largest-leaf recursion;
no-carry controls by direct path list generation rather than bit masks."""
from fractions import Fraction as F
from math import isqrt,prod
import json
B=10000

def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def factors(n):
    ans=[];i=2
    while i*i<=n:
        while n%i==0:ans.append(i);n//=i
        i+=1
    if n>1:ans.append(n)
    return ans
closures={}
for p in range(7,B+1,6):
    if not prime(p):continue
    f=factors(p+1)
    if 5 in f:continue
    ch=[q for q in f if q!=2]
    if len(ch)!=len(set(ch)) or any(q not in closures for q in ch):continue
    s={p};leaves=set()
    for q in ch:
        a,b=closures[q]
        if s.intersection(a):break
        s.update(a);leaves.update(b)
    else:
        if not ch:leaves={p}
        closures[p]=(frozenset(s),frozenset(leaves))
L=frozenset().union(*(v[1] for v in closures.values()))
opts={l:[(s,e,prod((F(p+1,p) for p in s),start=F(1))) for s,e in closures.values() if l in e] for l in L}
# Every high ancestor path above a prefix root contributes at most K.
# For high pure leaves, sum all eligible powers including composite labels.
h=1
while 2**h<=B+1:h+=2
S=F(2,2**h)*F(4,3);K=F(B+2,B)
lo=F(2097152,1678541);hi=F(2560,2047);T=F(5,4)
n=hits=0;maxbelow=F(0);minabove=None

def rec(L,used,value,r):
    global n,hits,maxbelow,minabove
    if L:
        l=max(L);rec(L-{l},used,value,r)
        for s,e,f in opts[l]:
            if e<=L:
                assert not used&s
                rec(L-e,used|s,value*f,r+1)
        return
    n+=1
    assert value!=T
    if value<T:
        U=value*K**r/(1-S)
        if U>=lo:hits+=1
        maxbelow=max(maxbelow,U)
    else:
        if value<=hi:hits+=1
        minabove=value if minabove is None else min(minabove,value)
rec(L,frozenset(),F(1),0)
assert n==398 and hits==0 and len(closures)==26
assert maxbelow==F(40281426137972736,32355093121484375)
assert minabove==F(16384,13081)

# Alternative enumeration of all increasing alternating-parity position lists.
N=12
paths=[]
def gen(prefix):
    paths.append(tuple(prefix))
    for i in range(prefix[-1]+1 if prefix else 1,N+1):
        if i%2==(0 if prefix and prefix[-1]%2 else 1):gen(prefix+[i])
gen([])
num=lambda p:sum(2**(N-i) for i in p)
nums=[num(p) for p in paths]
rows=checks=pairs=0
for i,p in enumerate(paths):
    for j in range(i,len(paths)):
        q=paths[j]; v=nums[i]+nums[j];pairs+=1
        if not 0<v<2**N:continue
        for M in range(6,N+1,2):
            if v<=2**N-3*2**(N-M):continue
            rows+=1
            # Direct multiplicity and pair checks without mask operations.
            assert all((k in p)+(k in q)==1 for k in range(1,M-2))
            for k in range(1,M-4,2):
                assert (k in p and k+1 in p) or (k in q and k+1 in q)
                checks+=1
# Verify exact numerical inequalities directly on rational inputs, including
# non-dyadic y in the interval to test the algebra beyond its application.
env=0
for n0 in range(1,81):
    for d0 in (64*n0,65*n0+1,129*n0+7):
        y=F(n0,d0); s0=y**3/(1-y*y)
        assert (1+y)*(1-s0)>1+y-2*y**3
        assert (1+y)/(1-s0)<1+y+2*y**3
        assert (1-y)*(1-2*y-y*y)>1-3*y
        env+=3
assert F(11,14)+F(5,32)+F(1,48)==F(647,672)<1-F(3,1024)
old=json.load(open('verification.json'))
assert len(paths)==old['carry_ray_masks'] and pairs==old['carry_pairs'] and rows==old['near_one_cases'] and checks==old['same_ray_pair_checks']
print(json.dumps(dict(status='INDEPENDENT_TWO_LEAF_CARRY_CHECKS_PASSED',pure_gap_closures=len(closures),pure_gap_leaves=sorted(L),pure_gap_packings=n,pure_gap_hits=hits,pure_gap_maxbelow=str(maxbelow),pure_gap_minabove=str(minabove),carry_pairs=pairs,near_one_cases=rows,same_ray_pair_checks=checks,independent_envelope_comparisons=env),indent=2,sort_keys=True))
