#!/usr/bin/env python3
"""Independent standard-library checks of the private-coordinate and grouped packing lemmas.
Synthetic arithmetic only; the actual-forest enumeration is in audit.py.
"""
from math import prod, gcd, isqrt
from itertools import combinations
from random import Random
from collections import defaultdict
import json
rng=Random(105220261206)
counts=defaultdict(int)
def val(a,p):
    k=0
    while a%p==0:a//=p;k+=1
    return k

def check_slice(base,G,charges,nums,classes,tag):
    # Enumerate sets of a fixed size directly, not the rectangular enumeration of audit.py.
    r=len(nums)
    for d in range(1,r):
        rows=[]
        for subset in combinations(range(r),d):
            h=sum(charges[i] for i in subset)
            P=prod(nums[i] for i in subset)
            key=classes(subset)
            rows.append((key,h,P))
        assert len(rows)==len(set(rows))
        # Instead of adjacent gaps, check every pair in every group.
        Gp=defaultdict(list)
        for key,h,P in rows:Gp[key].append((h,P))
        for gp in Gp.values():
            for (h,P),(j,Q) in combinations(gp,2):
                m=min(h,j)
                L=base**(h-m)*P;R=base**(j-m)*Q
                assert L!=R and (L-R)%G==0
                assert G<=max(P,Q)*base**abs(h-j)
                counts[tag+'_pair_checks']+=1
        C=len(Gp);N=len(rows);K=max(P for _,_,P in rows)
        W=max(h for _,h,_ in rows)-min(h for _,h,_ in rows)
        assert G**(N-C)<=K**(N-C)*base**(C*W)
        counts[tag+'_slices']+=1
        if G>K and N>C:counts[tag+'_nontrivial_slices']+=1

def inject(z,u):
    # Use cross multiplication to avoid Fraction or modular-order code.
    out=[]
    for d in range(len(z)+1):
        for a in combinations(range(len(z)),d):out.append((prod(z[i] for i in a),u**d))
    for (A,B),(C,D) in combinations(out,2):
        assert A*D!=B*C
        counts['private_cross_multiplication']+=1

pool=[n for n in range(3,160,2) if n!=5 and all(n%d for d in range(2,isqrt(n)+1))]
for _ in range(160):
    base=rng.choice([2,5]);other=7-base;r=rng.randint(2,5)
    sizes=[rng.randint(1,3) for i in range(r)];ps=rng.sample(pool,sum(sizes)+1);at=0;ts=[]
    for size in sizes:ts.append(prod(ps[at:at+size]));at+=size
    protected=ps[-1];G=protected*other**rng.randint(1,5);R=protected*prod(ts);M=G*prod(ts)
    v=0
    while base**(v+1)<M:v+=1
    u=M-base**v
    ss=[]
    for t in ts:
        s=t+rng.randint(1,4*t)
        while gcd(s,t)!=1:s+=1
        ss.append(s)
    bs=[val(s,base) for s in ss];cs=[val(s,other) for s in ss]
    assert max(bs)<=v
    z=[M//t*s-base**v for s,t in zip(ss,ts)]
    assert all(z_i%base**b==0 for z_i,b in zip(z,bs))
    nums=[z_i//base**b for z_i,b in zip(z,bs)]
    inject(z,u);check_slice(base,G,bs,nums,lambda a:0,'block_forward')
    V=base**(R.bit_length()+sum(bs)+8)*other**(sum(cs)+5);D=V-R
    zr=[V-R//t*s for s,t in zip(ss,ts)];m=[base**b*other**c for b,c in zip(bs,cs)]
    assert all(x>0 and x%y==0 for x,y in zip(zr,m))
    rev=[x//y for x,y in zip(zr,m)]
    inject(zr,D)
    gs=[gcd(x,y) for x,y in zip(nums,rev)]
    assert all(gcd(g,G)==1 for g in gs)
    gy=lambda a:prod(gs[i] for i in a)
    check_slice(base,G,bs,[x//g for x,g in zip(nums,gs)],gy,'block_reduced_forward')
    check_slice(base,protected,bs,[x//g for x,g in zip(rev,gs)],lambda a:(sum(cs[i] for i in a),gy(a)),'block_reduced_reverse')
    counts['synthetic_disjoint_blocks']+=1

# A nontrivial algebraic gap fixture: G=101, K=39, b=(5,3).
# These artificial b's are NOT actual v2(p+1); the fixture only tests the arithmetic theorem.
for G in range(51,1000,2):
    if gcd(G,33)!=1:continue
    M=33*G;u=(-11*G)%32
    if not u or gcd(u,M)!=1:continue
    z=[u+11*G,u+3*G]
    assert z[0]%32==0 and z[1]%8==0
    nums=[z[0]//32,z[1]//8]
    inject(z,u);check_slice(2,G,[5,3],nums,lambda a:0,'artificial_gap')
    counts['artificial_gap_models']+=1
assert counts['artificial_gap_nontrivial_slices']>0
print(json.dumps(dict(sorted(counts.items())),indent=2))
