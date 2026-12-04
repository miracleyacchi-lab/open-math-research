"""Absolute low-multiplier cap with the previously proved mandatory core.
Only sound compositeness rejections. No label/depth cutoff.
"""
import heapq,json
from itertools import product
from math import prod
from collections import Counter
from fractions import Fraction as F
from audit import admissible,partitions

B=50
M=[2,8,20,32,50]
blocks=[(31,61),(19,37,73),(7,13,103)]
# For all odd-e H2 these blocks occur, and have the specified unary edges.
assert sorted(m-1 for m in M if admissible(m-1))==sorted(b[0] for b in blocks)
def valuations(m):
    h=w=0
    while m%2==0:h+=1;m//=2
    while m%5==0:w+=1;m//=5
    assert m==1
    return h,w

def base(block):
    ms=[block[0]+1]+[(p+1)//q for q,p in zip(block,block[1:])]
    assert all((p+1)%q==0 for q,p in zip(block,block[1:])) and all(m in M for m in ms)
    assert all(admissible(p) for p in block)
    vs=[valuations(m) for m in ms]
    return (len(block),sum(h for h,w in vs),sum(w for h,w in vs),prod(F(p+1,p) for p in block))
# Independent maxima for vertex count, dyadic cost, five cost and abundance.
def join(x,y):return tuple(max(a,b) for a,b in zip(x,y))
def addroot(m,p,rows):
    h,w=valuations(m)
    return (1+sum(z[0] for z in rows),h+sum(z[1] for z in rows),w+sum(z[2] for z in rows),F(p+1,p)*prod(z[3] for z in rows))
D={};C=Counter();summaries=[]
for mask in sorted(range(1,8),key=lambda m:(m.bit_count(),m)):
    S={}
    if mask.bit_count()==1:
        b=blocks[mask.bit_length()-1];S[b[-1]]=base(b)
    for part in partitions(mask):
        if len(part)<2:continue
        for rows in product(*(D[b].items() for b in part)):
            q=prod(p for p,z in rows)
            for m in M:
                p=m*q-1;C['branch_checks']+=1
                if admissible(p):
                    v=addroot(m,p,[z for _,z in rows]);S[p]=join(S[p],v) if p in S else v
    # Heap is only a way to order a *complete* increasing closure.
    todo=list(S);heapq.heapify(todo);done=set()
    while todo:
        q=heapq.heappop(todo);assert q not in done;done.add(q)
        for m in M:
            p=m*q-1;C['unary_checks']+=1
            if admissible(p):
                assert p>q and p not in done
                v=addroot(m,p,[S[q]])
                if p in S:S[p]=join(S[p],v)
                else:S[p]=v;heapq.heappush(todo,p)
    assert done==set(S)
    # Independent closure check after the queue has emptied.
    for q,z in S.items():
        for m in M:
            p=m*q-1;C['closure_rechecks']+=1
            if admissible(p):assert p in S and join(S[p],addroot(m,p,[z]))==S[p]
    D[mask]=S
    mx=tuple(max(z[i] for z in S.values()) for i in range(4))
    summaries.append({'mask':mask,'roots':len(S),'N':mx[0],'H':mx[1],'W':mx[2],'max_label':max(S),'F_upper':str(mx[3])})

# Every actual clean forest is a packing of disjoint leaf masks.
forestmax={0:(0,0,0,F(1))}
for mask in range(1,8):
    best=(0,0,0,F(1))
    for part in partitions(mask):
        if any(not D[b] for b in part):continue
        z=[tuple(max(v[i] for v in D[b].values()) for i in range(4)) for b in part]
        best=join(best,(sum(r[0] for r in z),sum(r[1] for r in z),sum(r[2] for r in z),prod(r[3] for r in z)))
    forestmax[mask]=best

# Exhaust possible actual source integers IF the whole source is clean.
# The root products are an upper envelope (collisions not additionally removed).
def power_index(n,b):
    if n<1:return None
    j=0
    while n%b==0:n//=b;j+=1
    return j if n==1 else None
binary=set();five=set();source_rows=[]
for mask in range(8):
    for part in partitions(mask):
        for roots in product(*(D[b] for b in part)):
            R=prod(roots);C['source_root_products']+=1
            a=power_index(5*R-1,2)
            if a is not None:
                binary.add(a);source_rows.append({'source':2,'exponent':a,'roots':list(roots)})
            e=power_index(6*R-1,5)
            if e is not None:
                five.add(e);source_rows.append({'source':5,'exponent':e,'roots':list(roots)})
# Uniform contribution of all removed high nodes and their ancestors.
# This is valid independently of how many high vertices exist.
terms=[]
for h in range(1,21):
    for w in range(11):
        m=2**h*5**w
        if (h+w)%2 and m>B and admissible(m-1):terms.append(m)
leaf=sum((F(2,m-2) for m in terms),F(0))+3*(F(5,4*2**20)+F(1,4*5**10))
eta=leaf+F(20,21*79)
assert eta<F(3,40)
mx=forestmax[7]
out={'B':B,'multipliers':M,'mandatory_blocks':blocks,'states':sum(map(len,D.values())), 'forest_vertex_upper_bound':mx[0],'forest_dyadic_upper_bound':mx[1],'forest_five_upper_bound':mx[2],'forest_abundance_upper_bound':str(mx[3]),'label_upper_bound':max(max(S) for S in D.values()),'masks':summaries,'checks':dict(C),'clean_binary_exponents':sorted(binary),'clean_five_exponents':sorted(five),'source_rows':source_rows,'tail_leaf_terms':len(terms),'tail_log_upper_rational':str(eta),'tail_log_upper_simple':'3/40'}
print(json.dumps(out,indent=2,sort_keys=True))
