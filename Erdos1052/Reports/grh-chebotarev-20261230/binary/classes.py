"""Extra lower bounds on the number of multiply supplied odd primes."""
from verify import rows, conflict, v2
from itertools import combinations
from math import lcm,prod,gcd
from fractions import Fraction as F
from functools import lru_cache

# Find a conflict, returning the two paths from one of the known rows.
# If a row is unavailable, simply omit its descendants.
def witness(seed,skip):
    stack=[(p,j,()) for p,j in seed if p!=2]
    paths={}
    while stack:
        q,e,T=stack.pop()
        if q in skip:continue
        if q in paths:return frozenset(paths[q]+T+(q,))
        paths[q]=T+(q,)
        stack.extend((p,j,paths[q]) for p,j in rows.get(q**e+1,()) if p!=2)
    return frozenset()

@lru_cache(None)
def forced(seed,need,skip=frozenset()):
    if need<=0:return True
    C=witness(seed,skip)
    if not C:return False
    return all(forced(seed,need-1,skip|{q}) for q in sorted(C))

def normalize(d):
    return tuple(sorted((p,e) for p,e in rows[2**d+1] if p!=2))

def exclusion(d,r):
    seed=normalize(d)
    if not forced(seed,r):return None
    for pair in sorted(seed, reverse=True):
        small=tuple(x for x in seed if x!=pair)
        if forced(small,r):seed=small
    assert forced(seed,r)
    return tuple(q for q,_ in seed)


from collections import defaultdict
from math import prod
from itertools import product
from fractions import Fraction as F

def lower(vals):
    small=(3,5,7,11,13)
    def vp(n,p):
        e=0
        while n%p==0:n//=p;e+=1
        return e
    groups=defaultdict(list)
    unit=10**12
    for d,ps in vals:
        k=v2(d)
        x=d>>k
        req=tuple(vp(x,p) for p in small)
        v=x//prod(p**j for p,j in zip(small,req))
        assert v==1 or all(v%q for q in range(2,v))
        bad=tuple(p in ps for p in small)
        cost=int(unit*prod(F(p-1,p) for p in ps if p not in small))
        groups[k].append((req,bad,v,cost))
    total=F(0)
    for k,rows in groups.items():
        levels=[max(u[i] for u,_,_,_ in rows)+1 for i in range(len(small))]
        jumps=[[(e,F(p-1,p**(e+1))) for e in range(m)]+[(m,F(1,p**m))] for p,m in zip(small,levels)]
        for event in product(*jumps):
            vals,wt=zip(*event)
            scores={}
            for req,bad,v,c in rows:
                if all(j>=i and (j==i or not b) for j,i,b in zip(vals,req,bad)):
                    scores[v]=max(c,scores.get(v,0))
            left=F(1)
            contribution=F(0)
            for c,v in sorted(((v1,p) for p,v1 in scores.items()),reverse=True):
                contribution+=left*F(c,v*unit)
                if v==1:break
                left*=F(v-1,v)
            total+=contribution*prod(wt)*F(1,2**(k+1))
    return total

for r in range(2,9):
    vals=[]
    for d in range(1,201):
        ps=exclusion(d,r)
        if ps:vals.append((d,ps))
    t=lower(vals)
    print("at least",r,"base exponents",len(vals),"lower millionths",int(t*10**6),flush=True)
    if r==2:assert t>F(52,100)
    if not vals:break
    for d,ps in vals:print('progression',r,d,*ps)
    forced.cache_clear()
