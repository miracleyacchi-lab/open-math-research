"""Independent integer regression for marked-forest coefficient norms.
General synthetic trees are positive integer trees, not asserted prime forests.
This checker imports no primary audit. All calculations are exact integers.
"""
from collections import Counter
from itertools import combinations
import json
import random

RNG = random.Random(105220261208)
COUNTS = Counter()

def mul(a, b):
    c = {}
    for x, u in a.items():
        for y, v in b.items():
            z = tuple(i+j for i,j in zip(x,y))
            c[z] = c.get(z,0)+u*v
    return {x:v for x,v in c.items() if v}

def build(beta, rows, marked, groups=None, direct=1):
    gamma = 7-beta
    if groups is None:
        groups = {v:k for k,v in enumerate(sorted(marked))}
    dim = max(groups.values(), default=-1)+1
    zero = (0,)*dim
    polys, labels, resources, costs = [], [], [], []
    used = set()
    for i,(h,w,children) in enumerate(rows):
        assert all(j<i for j in children)
        assert not (used & set(children))
        used.update(children)
        ordinary = beta**h*gamma**w
        label = ordinary
        p = {zero:1}
        resource = gamma**w * (1 if i in marked else beta**h)
        cost = (3 if (not children and w==0) else 2) if i in marked else 1
        for child in children:
            label *= labels[child]
            p = mul(p,polys[child])
            resource *= resources[child]
            cost *= costs[child]
        label -= 1
        assert label >= 3 and label%2==1
        scalar = gamma**w * (1 if i in marked else beta**h)
        p = {m:scalar*c for m,c in p.items()}
        if i in marked:
            axis=groups[i]
            shifted={}
            for monomial,c in p.items():
                j=list(monomial);j[axis]+=1
                shifted[tuple(j)]=c
            p=shifted
        p[zero]=p.get(zero,0)-1
        p={m:c for m,c in p.items() if c}
        norm=sum(abs(c) for c in p.values())
        assert norm+1 <= cost*resource, (beta,rows,i,marked,norm,cost,resource)
        COUNTS['vertex_norm_checks']+=1
        polys.append(p);labels.append(label);resources.append(resource);costs.append(cost)
    roots=[i for i in range(len(rows)) if i not in used]
    forest={zero:direct}
    q=direct;t=direct;k=1
    for i in roots:
        forest=mul(forest,polys[i]);q*=labels[i];t*=resources[i];k*=costs[i]
    norm=sum(abs(c) for c in forest.values())
    assert norm<=k*t
    if roots:
        assert norm<=k*t-direct
    heights={}
    for v,group in groups.items():
        h=rows[v][0]
        assert group not in heights or heights[group]==h
        heights[group]=h
    evaluated=sum(c*beta**sum(m[j]*heights[j] for j in range(dim)) for m,c in forest.items())
    assert evaluated==q
    COUNTS['forest_norm_checks']+=1
    COUNTS['grouped_cases' if len(groups)>dim else 'independent_cases']+=1
    COUNTS['marked_occurrences']+=len(marked)
    COUNTS['pure_leaf_marks']+=sum(not rows[v][2] and rows[v][1]==0 for v in marked)
    return norm,k*t,q

def generate(beta,size,chain=False):
    frontier=[];rows=[]
    for i in range(size):
        if chain:
            children=[i-1] if i else []
        else:
            count=RNG.randrange(min(4,len(frontier))+1)
            children=RNG.sample(frontier,count)
            frontier=[v for v in frontier if v not in children]
        h=RNG.randrange(1,8) if beta==2 else RNG.randrange(0,7)
        w=RNG.randrange(0,4) if beta==2 else RNG.randrange(1,5)
        if not children and beta**h*(7-beta)**w<4:
            if beta==2:h=2
            else:w=2
        rows.append((h,w,children));frontier.append(i)
    return rows

for beta in (2,5):
    for case in range(1200):
        rows=generate(beta,RNG.randrange(1,38))
        marked=set(RNG.sample(range(len(rows)),RNG.randrange(min(8,len(rows))+1)))
        build(beta,rows,marked,direct=(7-beta)**RNG.randrange(0,4))
        if case%3==0:
            unique=sorted({rows[v][0] for v in marked})
            groups={v:unique.index(rows[v][0]) for v in marked}
            build(beta,rows,marked,groups,direct=(7-beta)**RNG.randrange(0,4))
    for size in (1,2,3,5,10,20,50,100,200):
        rows=generate(beta,size,chain=True)
        build(beta,rows,{0})
        build(beta,rows,{size-1})
        build(beta,rows,set(RNG.sample(range(size),min(6,size))))
        COUNTS['long_chain_cases']+=3

# The constant 3 for a marked pure leaf is asymptotically sharp in positive
# integer chains: leaf = x-1, then k rows of multiplier 2.
for k in range(1,151):
    rows=[(2,0,[])]+[(1,0,[i-1]) for i in range(1,k+1)]
    norm,bound,q=build(2,rows,{0})
    assert norm==3*2**k-1
    assert bound==3*2**k
    COUNTS['sharp_pure_leaf_chains']+=1

# Genuine exact-E controls. All are outside literal H2, with e<41.
fixtures=[(2,1,[3]),(6,1,[3,7,13]),(18,4,[3,7,11,13,19,37,79,109,157,313])]
for a,e,P in fixtures:
    lhs=(2**a+1)*(5**e+1)
    rhs=2**(a+1)*5**e
    for p in P:lhs*=p+1;rhs*=p
    assert lhs==rhs
    COUNTS['actual_E_controls']+=1
    for beta,n in ((2,a),(5,e)):
        source=beta**n+1;gamma=7-beta
        direct=1
        while source%gamma==0:source//=gamma;direct*=gamma
        roots=[p for p in P if source%p==0]
        chosen=set()
        def include(p):
            if p in chosen:return
            chosen.add(p)
            for q in P:
                if (p+1)%q==0:include(q)
        for p in roots:include(p)
        values=sorted(chosen);rows=[]
        for p in values:
            x=p+1;h=w=0
            while x%beta==0:x//=beta;h+=1
            while x%gamma==0:x//=gamma;w+=1
            children=[j for j,q in enumerate(values) if x%q==0]
            prod=1
            for j in children:prod*=values[j]
            assert prod==x
            rows.append((h,w,children))
        for mask in range(1<<len(rows)):
            marked={j for j in range(len(rows)) if mask>>j&1}
            norm,bound,q=build(beta,rows,marked,direct=direct)
            assert q==beta**n+1
            COUNTS['actual_source_mark_subsets']+=1
        COUNTS['actual_source_forests']+=1

print(json.dumps({'status':'PASS','scope':'exact coefficient arithmetic; synthetic trees are not H2 witnesses','counts':dict(sorted(COUNTS.items()))},sort_keys=True,indent=2))
