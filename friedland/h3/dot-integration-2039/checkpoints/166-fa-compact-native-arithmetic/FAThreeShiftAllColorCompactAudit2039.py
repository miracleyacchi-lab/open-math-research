#!/usr/bin/env python3
"""Replay ALL existing 334 native h3 plans using literal per-weight
recipient color words. No new packet search/geometry/Lean. In main/tail
physical owner position j, preceding color weights contribute 1, and own
color contributes d-j. This is exactly the previously checked binary
slot34 formula, applied separately to each of the three recipient colors.
"""
from pathlib import Path
import csv,json,collections,hashlib
P=Path(__file__).resolve().parent;srcpath=P/'FA-Hall738-paper-candidates.tsv';inpath=P/'FA-HallThree-packets.tsv'
src={}
for l in srcpath.read_text().splitlines()[1:]:
 x=json.loads(l.split('\t')[-1]);src[tuple(x[k] for k in ['a','b','c','r'])]=x
out=[];seen={};failed=[];stats=collections.Counter();minpay=minenough=None;maxarm=0
for row in list(csv.reader(inpath.open(),delimiter='\t'))[1:]:
 a,b,c,r,s=map(int,row[:5]);owners=json.loads(row[5]);base=src[(a,b,c,r)]
 assert base['nativeCells'] and base['h']==3 and base['s']==s and len(owners)==a
 Mlist=[];Dlist=[];groups=[];compact=[]
 for i,o in enumerate(owners):
  d,M=o['d'],o['M'];dest=o['dest'];assert o['owner']==i and M==base['M'][i] and d==base['d'][i]
  assert dest==[(i+s+j)%a for j in range(3)] and all(v not in(i,(i+1)%a) for v in dest)
  G=[];keygroups=[];loads=[0,0,0]
  def add(n,k,q,col):
   col=tuple(col);assert n==k+q and k>=d+1 and 0<=q<=d and len(col)==d+q and all(x in (0,1,2) for x in col)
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
   sums=[sum(x[h] for x in slots) for h in range(3)]
   wt=[k+d+1-2*j for j in range(1,d+1)]+[d+q+1-2*h for h in range(1,q+1)]
   assert sums==[sum(w for j,w in enumerate(wt) if col[j]==h) for h in range(3)]
   for h in range(3):loads[h]+=sums[h]
   G.append((n,[(dest[h],[x[h] for x in slots]) for h in range(3)]));keygroups.append((n,k,q,col));stats['groups']+=1;stats['threeColorGroups']+=int(len(set(col))==3)
  for o1 in o['ordinary']:
   for n in o1['lengths']:add(n,n,0,[o1['target']]*d)
  for z in o['special']:add(z['p'],z['k'],z['q'],z['target'])
  assert sum(x[0] for x in G)==M and loads==o['dem'] and sum(loads)==d*M
  key=(d,M,tuple(keygroups));seen.setdefault(key,len(seen));compact.append(seen[key]);Mlist.append(M);Dlist.append(d);groups.append(G);stats['owners']+=1
 assert sum(Mlist)==r
 maxArm=[];paid=[];room=[]
 for g in range(a):
  ell=base['ell'][g];K=base['K'][g];Z=base['Z'][g];N=base['N'][g];assert N==r-Mlist[g]-Mlist[(g-1)%a]
  active=[]
  for i,G in enumerate(groups):
   for n,targets in G:
    for j,ar in targets:
     if j==g and any(ar):active.append((n,ar,Dlist[i]));assert i not in(g,(g-1)%a) and n<=ell
  res=sum(x[0] for x in active);z=sum(sum(x[1]) for x in active);assert z==Z
  D=max((d for _,_,d in active),default=0);pay=K*ell-res-Z-(ell-1)*D;en=N+Z-K*ell
  if not(pay>=0 and en>=0 and Mlist[g]+Mlist[(g-1)%a]<=c and all(K<=m for m in Mlist)):failed.append(dict(key=[a,b,c,r,s],g=g,pay=pay,enough=en))
  maxArm.append(D);paid.append(pay);room.append(en);stats['receivers']+=1;minpay=pay if minpay is None else min(minpay,pay);minenough=en if minenough is None else min(minenough,en);maxarm=max(maxarm,D)
 out.append(dict(a=a,b=b,c=c,r=r,s=s,plans=compact,maxArm=maxArm,paidSlack=paid,enoughSlack=room))
plans=[None]*len(seen)
for k,i in seen.items():plans[i]=k
summary=dict(status='Arithmetic replay ONLY; generic multi-color physical owner theorem not yet accepted',formats=len(out),distinctPlans=len(plans),**stats,failed=len(failed),minPaid=minpay,minEnough=minenough,maxArm=maxarm,sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (srcpath,inpath)})
for n,data in [('owners-334',out),('unique-plans',plans),('failures',failed),('summary',summary)]:
 (P/f'FA-ThreeShiftAllColor-{n}.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
print(json.dumps(summary,indent=2))
