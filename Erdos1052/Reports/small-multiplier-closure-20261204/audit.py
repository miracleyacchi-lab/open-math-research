"""All-size overenumeration, no numerical cutoff on label or depth.
A failed strong test certifies compositeness; a pass is *not* relied on as proof of primality.
"""
import heapq,json
from itertools import product
from math import prod
from collections import Counter
from functools import lru_cache

SMALL=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
BASES=(2,3,5,7,11,13,17)

def admissible(p):
    if p<=5 or p%3!=1:return False
    for q in SMALL:
        if p%q==0:return p==q
    # Reject only via a strong Fermat compositeness witness.
    d=p-1;s=0
    while d%2==0:d//=2;s+=1
    for a in BASES:
        x=pow(a,d,p)
        if x in (1,p-1):continue
        for _ in range(s-1):
            x=x*x%p
            if x==p-1:break
        else:return False
    return True

@lru_cache(None)
def partitions(mask):
    if not mask:return ((),)
    low=mask&-mask; sub=mask; out=[]
    while sub:
        if sub&low:
            out.extend((sub,)+z for z in partitions(mask^sub))
        sub=(sub-1)&mask
    return tuple(out)

def enumerate_bound(B):
    # All smooth m=2^h5^w<=B, h>=1, h+w odd.
    ms=sorted(2**h*5**w for h in range(1,B.bit_length()+1) for w in range(B.bit_length()+1) if h+w&1 and 2**h*5**w<=B)
    leaves=[m-1 for m in ms if admissible(m-1)]
    D={}; checks=Counter(); summaries=[]
    for mask in sorted(range(1,1<<len(leaves)),key=lambda m:(m.bit_count(),m)):
        S={}
        if mask.bit_count()==1:S[leaves[mask.bit_length()-1]]=1
        for blocks in partitions(mask):
            if len(blocks)<2:continue
            for values in product(*(D[b].items() for b in blocks)):
                rootprod=prod(p for p,n in values); size=1+sum(n for p,n in values)
                for m in ms:
                    p=m*rootprod-1;checks['branch_tests']+=1
                    if admissible(p):S[p]=max(S.get(p,0),size)
        # Strict increase guarantees that every predecessor was processed
        # before the next root. The queue must actually empty.
        todo=list(S);heapq.heapify(todo);done=set()
        while todo:
            q=heapq.heappop(todo)
            assert q not in done;done.add(q)
            for m in ms:
                p=m*q-1;checks['unary_tests']+=1
                if admissible(p):
                    assert p>q and p not in done
                    if p not in S:heapq.heappush(todo,p)
                    S[p]=max(S.get(p,0),S[q]+1)
        assert done==set(S)
        # Recheck transition closure independently of the insertion order.
        for q,n in S.items():
            for m in ms:
                p=m*q-1;checks['closure_rechecks']+=1
                if admissible(p):assert p in S and S[p]>=n+1
        D[mask]=S
        summaries.append({'mask':mask,'roots':len(S),'max_vertices':max(S.values(),default=0),'max_label':max(S,default=0)})
    # A true forest is a collection of disjoint leaf subsets; unused leaves allowed.
    f={0:0}
    for mask in range(1,1<<len(leaves)):
        sub=mask;best=f[mask^(mask&-mask)]
        while sub:
            if D[sub]:best=max(best,max(D[sub].values())+f[mask^sub])
            sub=(sub-1)&mask
        f[mask]=best
    return {'B':B,'multipliers':ms,'possible_leaves':leaves,'states':sum(len(s) for s in D.values()),'forest_vertex_upper_bound':f[(1<<len(leaves))-1],'label_upper_bound':max((p for s in D.values() for p in s),default=0),'masks':summaries,'checks':dict(checks)}

if __name__=='__main__':
    print(json.dumps([enumerate_bound(B) for B in (20,32)],indent=2,sort_keys=True))
