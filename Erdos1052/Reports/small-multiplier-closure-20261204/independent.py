"""Independent closure verification: FIFO reachability, then backwards DP.
All filters are sound compositeness tests; no assumed limit on primes/depth.
"""
from itertools import product
from math import prod
from collections import deque
from functools import lru_cache
import json

TRIAL=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)

def possible(p):
    if p<=5 or p%3!=1:return False
    for r in TRIAL:
        if p%r==0:return p==r
    d=(p-1)//((p-1)&-(p-1));s=((p-1)&-(p-1)).bit_length()-1
    for b in (2,3,5,7,11,13,17,19,23,29,31):
        if pow(b,d,p)==1:continue
        if not any(pow(b,d<<j,p)==p-1 for j in range(s)):return False
    return True

@lru_cache(None)
def parts(mask):
    if not mask:return ((),)
    k=mask&-mask;free=mask^k;rest=free;out=[]
    while True:
        out.extend((k|rest,)+r for r in parts(free^rest))
        if rest==0:break
        rest=(rest-1)&free
    return tuple(out)

def hw(m):
    h=w=0
    while m%2==0:h+=1;m//=2
    while m%5==0:w+=1;m//=5
    assert m==1
    return h,w

def vmax(old,new):return tuple(max(a,b) for a,b in zip(old,new))
def add(m,rows):
    h,w=hw(m)
    return 1+sum(z[0] for z in rows),h+sum(z[1] for z in rows),w+sum(z[2] for z in rows)
def build(B,blocks):
    M=sorted(2**h*5**w for h in range(1,8) for w in range(5) if (h+w)%2 and 2**h*5**w<=B)
    assert sorted(m-1 for m in M if possible(m-1))==sorted(b[0] for b in blocks)
    S={};weights={}
    for mask in sorted(range(1,1<<len(blocks)),key=lambda m:(m.bit_count(),m)):
        seed={}
        if mask.bit_count()==1:
            b=blocks[mask.bit_length()-1];ms=[b[0]+1]+[(p+1)//q for q,p in zip(b,b[1:])]
            v=[hw(m) for m in ms];seed[b[-1]]=(len(b),sum(x[0] for x in v),sum(x[1] for x in v))
        for par in parts(mask):
            if len(par)==1:continue
            for roots in product(*(S[t] for t in par)):
                for m in M:
                    p=m*prod(roots)-1
                    if possible(p):
                        z=add(m,[weights[t][r] for t,r in zip(par,roots)])
                        seed[p]=vmax(seed.get(p,(0,0,0)),z)
        # First find all labels, independent of weight propagation.
        labels=set(seed);todo=deque(labels)
        while todo:
            p=todo.popleft()
            for m in M:
                q=m*p-1
                if q not in labels and possible(q):labels.add(q);todo.append(q)
        S[mask]=labels;W={}
        # Then compute bounds backwards from q+1 divisible by m.
        for q in sorted(labels):
            z=seed.get(q,(0,0,0))
            for m in M:
                p,r=divmod(q+1,m)
                if r==0 and p in W:z=vmax(z,add(m,[W[p]]))
            assert z[0]>0;W[q]=z
        weights[mask]=W
    full=(1<<len(blocks))-1;mx=(0,0,0)
    for par in parts(full):
        if all(S[b] for b in par):
            z=tuple(sum(max(v[i] for v in weights[b].values()) for b in par) for i in range(3))
            mx=vmax(mx,z)
    return S,weights,mx

out=[]
for B,blocks in [(20,[(7,),(19,)]),(32,[(7,),(19,),(31,)]),(50,[(31,61),(19,37,73),(7,13,103)])]:
    S,W,mx=build(B,blocks)
    row={'B':B,'states':sum(map(len,S.values())),'forest_vertex_upper_bound':mx[0],'forest_dyadic_upper_bound':mx[1],'forest_five_upper_bound':mx[2],'label_upper_bound':max(p for A in S.values() for p in A)}
    if B==50:
        products=set()
        for mask in range(8):
            for par in parts(mask):products.update(prod(p) for p in product(*(S[b] for b in par)))
        # Instead of extracting an exponent, generate exact powers until
        # exceeding the independently enumerated maximum product.
        limit=max(products); aa=[]; ee=[];a=1
        while 2**a+1<=5*limit:
            Q,r=divmod(2**a+1,5)
            if r==0 and Q in products:aa.append(a)
            a+=1
        e=1
        while 5**e+1<=6*limit:
            Q,r=divmod(5**e+1,6)
            if r==0 and Q in products:ee.append(e)
            e+=1
        row.update({'distinct_root_products':len(products),'clean_binary_exponents':aa,'clean_five_exponents':ee})
    out.append(row)
primary=json.load(open('verification.json'));core=json.load(open('core_verification.json'))
for r,p in zip(out,primary+[core]):
    for k in ('B','states','forest_vertex_upper_bound','label_upper_bound'):assert r[k]==p[k],(k,r,p)
for k in ('forest_dyadic_upper_bound','forest_five_upper_bound','clean_binary_exponents','clean_five_exponents'):assert out[-1][k]==core[k]
print(json.dumps(out,sort_keys=True,indent=2))
