#!/usr/bin/env python3
"""Exact arithmetic-only replacement of original native h=3 THREE-color packets
by partitions into <=2-color ordinary 7.34 packets, preserving lengths and each
receiver's original total arms. No old rank or geometric search. Each replacement
of one old packet occupies <=its original reserved length at every receiver,
because every new packet has <=3 of the same colors and the lengths partition p.
The original maxArm=d bound and original ell cap remain valid. A second stage
may repartition an entire owner while allowing only its existing reserved-length
budgets, then use existing receiver surplus; all results independently replayed.
Negative outcome is only a packet-method failure, not a rank or FA claim."""
from pathlib import Path
import json,itertools,functools,collections,hashlib
W=Path(__file__).resolve().parent
P=W.parent/'h3-dot-fa-window'
assert (P/'FA-ThreeShiftAllColor-owners-334.json').exists()
rows=json.loads((P/'FA-ThreeShiftAllColor-owners-334.json').read_text())
old=json.loads((P/'FA-ThreeShiftAllColor-unique-plans.json').read_text())

def weights(d,k,q):
    return [k+d-1-2*j for j in range(d)]+[d+q-1-2*j for j in range(q)]
def amounts(d,g):
    n,k,q,col=g
    assert n==k+q and k>=d+1 and q<=d and len(col)==d+q
    w=weights(d,k,q)
    return tuple(sum(x for x,h in zip(w,col) if h==i) for i in range(3))
def reserved(d,gs):
    tot=[0]*3
    for g in gs:
      for i,x in enumerate(amounts(d,g)):
        if x:tot[i]+=g[0]
    return tuple(tot)
def total(d,gs):
    return tuple(sum(amounts(d,g)[i] for g in gs) for i in range(3))

@functools.lru_cache(None)
def opts(d,p):
    # Each q and each binary mask, exact two colors. Deduplicate arithmetic.
    out={}
    for q in range(min(d,p-d-1)+1):
      k=p-q; w=weights(d,k,q)
      for i,j in [(0,1),(0,2),(1,2)]:
        for mask in range(1<<(d+q)):
          col=tuple(j if mask>>h&1 else i for h in range(d+q))
          a=amounts(d,(p,k,q,col))
          out.setdefault(a,(p,k,q,col))
    return tuple(out.items())

@functools.lru_cache(None)
def solve(d,p,x,y,z,ell,cap):
    # Exact finite integer recurrence, reserve cap accounted per color.
    v=(x,y,z)
    if min(v)<0 or min(cap)<0 or sum(v)!=d*p:return None
    if p==0:return ()
    if p<d+1:return None
    for n in range(p,d,-1):
      if 0<p-n<d+1:continue
      for a,g in opts(d,n):
        if any(a[i]>v[i] or (a[i] and (n>ell[i] or n>cap[i])) for i in range(3)):continue
        res=tuple(v[i]-a[i] for i in range(3))
        rem=tuple(cap[i]-n*bool(a[i]) for i in range(3))
        child=solve(d,p-n,*res,ell,rem)
        if child is not None:return (g,)+child
    return None

def group_two(d,g,ell):
    p=g[0]
    if len(set(g[3]))<=2:return [g]
    v=amounts(d,g)
    if p<2*(d+1):return None
    return solve(d,p,*v,ell,(p,p,p))

def binary_group(d,g):
    p,k,q,col=g
    z=sorted(set(col));assert 1<=len(z)<=2
    a=z[0];b=z[-1]
    mask=sum((1<<i) for i,x in enumerate(col) if x==b and a!=b)
    return (p,k,q,mask,a,b)

# Original exact receiver ell, K, N, Z are reconstructed from physical owner
# sizes and group formulas. In the second pass the same actual owner totals
# are maintained and every accepted receiver's original paid gate rechecked.
stats=collections.Counter();result=[];failed=[];seen={}
for row in rows:
    a,b,c,r,s=(row[k] for k in ('a','b','c','r','s'))
    data=[old[idx] for idx in row['plans']]
    M=[o[1] for o in data];assert sum(M)==r
    E=[c-M[i]-M[(i-1)%a] for i in range(a)]
    def dest(i,j):return (i+s+j)%a
    # Local group changes can only decrease res. Preserve existing row's maxArm.
    slack=list(row['paidSlack']); new=[];bad=[]
    for i,(d,m,gs) in enumerate(data):
      gs=tuple((p,k,q,tuple(col)) for p,k,q,col in gs)
      ell=tuple(E[dest(i,j)] for j in range(3))
      if all(len(set(g[3]))<=2 for g in gs):
        new.append(gs);continue
      subs=[group_two(d,g,ell) for g in gs]
      stats['three_owner']+=1
      if all(x is not None for x in subs):
        out=tuple(q for xs in subs for q in xs)
        stats['group_replaced_owner']+=1
      else:
        oldCap=reserved(d,gs); t=total(d,gs)
        # First seek an owner-global repartition that increases no receiver reserve.
        out=solve(d,m,*t,ell,oldCap)
        if out is not None:stats['owner_replaced_no_increase']+=1
        else:
          # Optional exact current receiver slack spend. Slack is an upper bound
          # on additional reservation length with the same bank weights and sent.
          cap=tuple(min(m,oldCap[j]+slack[dest(i,j)]) for j in range(3))
          out=solve(d,m,*t,ell,cap)
          if out is not None:stats['owner_replaced_slack']+=1
      if out is None:
        bad.append(i);new.append(gs);stats['owner_still_three']+=1;continue
      assert sum(g[0] for g in out)==m and total(d,out)==total(d,gs)
      aa=reserved(d,gs);bb=reserved(d,out)
      for j in range(3):
        slack[dest(i,j)]+=aa[j]-bb[j]
        assert slack[dest(i,j)]>=0
      new.append(out)
    if bad:
      failed.append(dict(key=[a,b,c,r,s],owners=bad))
      continue
    # Exact independent arithmetic replay. Not merely the optimization bound.
    res=[0]*a;sent=[0]*a
    for i,(d,m,gs0) in enumerate(data):
      gs=new[i]
      assert sum(g[0] for g in gs)==m and total(d,gs)==total(d,gs0)
      for gg in gs:
        n,k,q,col=gg
        assert len(set(col))<=2
        slots=[]
        for j in range(k):
          ar=[0,0,0]
          for h in range(min(j,d)):ar[col[h]]+=1
          if j<d:ar[col[j]]+=d-j
          slots.append(ar)
        for j in range(q):
          ar=[0,0,0]
          for h in range(j):ar[col[d+h]]+=1
          ar[col[d+j]]+=d-j
          slots.append(ar)
        assert len(slots)==n and all(sum(x)==d and min(x)>=0 for x in slots)
        v=amounts(d,gg);assert v==tuple(sum(x[j] for x in slots) for j in range(3))
        for j,x in enumerate(v):
          if x:
            u=dest(i,j);assert i not in(u,(u-1)%a) and n<=E[u] and d<=row['maxArm'][u]
            res[u]+=n;sent[u]+=x
    paid=[];enough=[]
    for i in range(a):
      K=b-M[i];N=r-M[i]-M[(i-1)%a]
      assert E[i]>=0 and all(K<=m for m in M)
      p=K*E[i]-res[i]-sent[i]-(E[i]-1)*row['maxArm'][i]
      en=N+sent[i]-K*E[i]
      assert p>=0 and en==row['enoughSlack'][i] and p==slack[i]
      paid.append(p);enough.append(en)
    idx=[]
    for i,gs in enumerate(new):
      d,m,_=data[i]
      key=(d,m,tuple(binary_group(d,g) for g in gs))
      seen.setdefault(key,len(seen));idx.append(seen[key])
    result.append(dict(a=a,b=b,c=c,r=r,s=s,plans=idx,maxArm=row['maxArm'],paidSlack=paid,enoughSlack=enough))
plans=[None]*len(seen)
for k,i in seen.items():plans[i]=k
summary=dict(status='Exact arithmetic candidate plans; no geometry, rank, true FA membership, or closure claim',original=len(rows),twoColor=len(result),remaining=len(failed),distinctPlans=len(plans),**stats,optsCache=str(opts.cache_info()),solveCache=str(solve.cache_info()),sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (P/'FA-ThreeShiftAllColor-owners-334.json',P/'FA-ThreeShiftAllColor-unique-plans.json')})
for n,v in [('owners',result),('unique-plans',plans),('failures',failed),('summary',summary)]:
 (W/f'FA-ThreeColorRepartition-{n}.json').write_text(json.dumps(v,separators=(',',':'))+'\n')
print(json.dumps(summary,indent=2))
