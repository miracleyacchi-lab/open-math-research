from fractions import Fraction as Q
from math import isqrt
from itertools import combinations_with_replacement, permutations, product
import json

def isprime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n)+1))

def path_cap(p):
    z, prod, caps, chain = p, Q(1), [], []
    while isprime(z):
        chain.append(z)
        prod *= Q(z+1,z)
        caps.append(prod*Q(8*z,8*z-2))
        z=2*z-1
    return max(caps), chain, z

H,W=12,4
weights=Q(0)
leaves=[]
for h in range(1,H+1):
    for w in range(W+1):
        if (h+w)%2!=1: continue
        p=2**h*5**w-1
        weights+=Q(2,p+1)
        if p not in (2,5) and isprime(p): leaves.append(p)
leaves.sort()
tail=Q(55,36)-weights
assert tail==Q(197,288000)
small=[7,19,31,79,127,199]
paths={p:path_cap(p) for p in small}
A=[7,19,31,79]
U=[Q(153,100),Q(1219,1000),Q(1109,1000),Q(1053,1000),Q(1029,1000)]
caps=[]
for j in range(5):
    C=1/(1-tail)
    for p in leaves:
        if p not in A[:j]:
            C*=paths[p][0] if p in paths else Q(p+1,p-1)
    assert C<U[j]
    caps.append(C)
lam=Q(65534,65535)
T={c:Q(5**c,2**((5**c).bit_length()-1)) for c in range(1,28)}
L={c:lam*T[c] for c in T}
for c in T:
    assert T[c]/2<=lam and 2*T[c]>=2/lam
allowed={}
for c in T:
    if L[c]>U[0]: continue
    allowed[c]=A[:next(j for j in range(1,5) if L[c]>U[j])]
base={0:Q(4,3)} # 0 = charge >=28, discount zero
for c in T:
    if T[c]/lam>=Q(4,3): base[c]=max(L[c],Q(4,3))

def discount(c): return 28-c if c else 0

def enum_multisets(anchors, bound, use_base=True):
    best=-1; examples=[]; valid=0
    B=base if use_base else {0:Q(1)}
    for b,bl in B.items():
        for k in range(len(anchors)+1):
            for cs in combinations_with_replacement(allowed,k):
                f=bl
                for c in cs: f*=L[c]
                if f>=bound: continue
                if not any(all(p in allowed[c] for p,c in zip(ps,cs)) for ps in permutations(anchors,k)): continue
                valid+=1
                d=(discount(b) if use_base else 0)+sum(map(discount,cs))
                if d>best: best=d; examples=[]
                if d==best: examples.append([b,list(cs)])
    return best,valid,examples

def independent(anchors,bound,use_base=True):
    B=base if use_base else {0:Q(1)}
    best=-1
    # assign directly to each anchor, allowing unused anchors (0)
    choices=[[0]+[c for c in allowed if p in allowed[c]] for p in anchors]
    for b,bl in B.items():
        for cs in product(*choices):
            f=bl
            for c in cs:
                if c:f*=L[c]
            if f>=bound:continue
            best=max(best,(discount(b) if use_base else 0)+sum(map(discount,cs)))
    return best
cases=[]
for name,anchors,limit,has_base,expected in [
    ('e=2 mod 4',[19,31,79],Q(13,8),True,29),
    ('e=4 mod 8',[7,19,31],Q(313,160),True,53),
    ('3-free product <3/2',A,Q(3,2),False,48),
    ('3-free product <2',A,Q(2),False,60),
]:
    best,valid,examples=enum_multisets(anchors,limit,has_base)
    assert best==independent(anchors,limit,has_base)==expected
    cases.append(dict(case=name,max_discount=best,admissible_relaxed_profiles=valid,examples=examples[:8]))
print(json.dumps(dict(rectangle=[H,W],prime_leaves=leaves,tail=str(tail),path_caps={str(p):[str(x[0]),x[1],x[2]] for p,x in paths.items()},envelopes=[str(x) for x in caps],rational_upper_caps=[str(x) for x in U],charge_anchor_sets=allowed,base_choices=list(base),cases=cases),indent=2))
