#!/usr/bin/env python3
"""Replay existing native h3 allocations ONLY when every individual
packet's actual derivative colors use at most two recipients. Encode
pure ordinary groups by a second distinct allowed zero-demand side.
No new local plan search. Genuine three-color groups stay out.
"""
from pathlib import Path
import csv,json,collections,hashlib
P=Path(__file__).resolve().parent;srcpath=P/'FA-Hall738-paper-candidates.tsv';inpath=P/'FA-HallThree-packets.tsv'
src={}
for l in srcpath.read_text().splitlines()[1:]:
 x=json.loads(l.split('\t')[-1]);src[tuple(x[k] for k in ['a','b','c','r'])]=x
out=[];seen={};threeColor=[];failed=[];stats=collections.Counter();minpay=minenough=None;maxarm=0
for row in list(csv.reader(inpath.open(),delimiter='\t'))[1:]:
 a,b,c,r,s=map(int,row[:5]);owners=json.loads(row[5]);base=src[(a,b,c,r)]
 assert base['nativeCells'] and base['h']==3 and base['s']==s and len(owners)==a
 bad=[dict(owner=o['owner'],p=z['p'],colors=z['target']) for o in owners for z in o['special'] if len(set(z['target']))>2]
 if bad:
  threeColor.append(dict(a=a,b=b,c=c,r=r,s=s,groups=bad));stats['excludedTrueThreeColorGroups']+=len(bad);continue
 Mlist=[];Dlist=[];groups=[];compact=[]
 for i,o in enumerate(owners):
  d,M=o['d'],o['M'];dest=o['dest'];assert o['owner']==i and M==base['M'][i] and d==base['d'][i]
  assert dest==[(i+s+j)%a for j in range(3)] and all(v not in(i,(i+1)%a) for v in dest)
  G=[];keygroups=[];loads=[0,0,0]
  def add(n,k,q,mask,ia,ib):
   assert ia!=ib and n==k+q and k>=d+1 and 0<=q<=d
   bArm=[sum((mask>>h)&1 for h in range(min(j,d)))+max(0,d-j)*((mask>>j)&1 if j<d else 0) for j in range(k)]
   bArm.extend(sum((mask>>(d+h))&1 for h in range(j))+(d-j)*((mask>>(d+j))&1) for j in range(q))
   assert len(bArm)==n and all(0<=x<=d for x in bArm)
   aArm=[d-x for x in bArm];loads[ia]+=sum(aArm);loads[ib]+=sum(bArm)
   G.append((n,dest[ia],aArm,dest[ib],bArm));keygroups.append((n,k,q,mask,ia,ib))
  for o1 in o['ordinary']:
   ia=o1['target'];ib=(ia+1)%3
   for n in o1['lengths']:add(n,n,0,0,ia,ib)
  for z in o['special']:
   colors=sorted(set(z['target']));ia=colors[0];ib=colors[1] if len(colors)>1 else (ia+1)%3
   mask=sum(1<<j for j,x in enumerate(z['target']) if x==ib)
   assert all(x in(ia,ib) for x in z['target'])
   add(z['p'],z['k'],z['q'],mask,ia,ib)
  assert sum(x[0] for x in G)==M and loads==o['dem'] and sum(loads)==d*M
  key=(d,M,tuple(keygroups));seen.setdefault(key,len(seen));compact.append(seen[key]);Mlist.append(M);Dlist.append(d);groups.append(G);stats['owners']+=1
 assert sum(Mlist)==r
 maxArm=[];paid=[];room=[]
 for g in range(a):
  ell=base['ell'][g];K=base['K'][g];Z=base['Z'][g];N=base['N'][g];assert N==r-Mlist[g]-Mlist[(g-1)%a]
  active=[]
  for i,G in enumerate(groups):
   for n,ja,A,jb,B in G:
    if ja==g and any(A):active.append((n,A,Dlist[i]));assert i not in(g,(g-1)%a) and n<=ell
    if jb==g and any(B):active.append((n,B,Dlist[i]));assert i not in(g,(g-1)%a) and n<=ell
  res=sum(x[0] for x in active);z=sum(sum(x[1]) for x in active);assert z==Z
  D=max((d for _,_,d in active),default=0);pay=K*ell-res-Z-(ell-1)*D;en=N+Z-K*ell
  if not(pay>=0 and en>=0 and Mlist[g]+Mlist[(g-1)%a]<=c and all(K<=m for m in Mlist)):failed.append(dict(key=[a,b,c,r,s],g=g,pay=pay,enough=en))
  maxArm.append(D);paid.append(pay);room.append(en);stats['receivers']+=1;minpay=pay if minpay is None else min(minpay,pay);minenough=en if minenough is None else min(minenough,en);maxarm=max(maxarm,D)
 out.append(dict(a=a,b=b,c=c,r=r,s=s,plans=compact,maxArm=maxArm,paidSlack=paid,enoughSlack=room))
plans=[None]*len(seen)
for k,i in seen.items():plans[i]=k
summary=dict(status='Arithmetic replay: only groups using <=2 actual colors; no FA membership or general physical theorem claim',formats=len(out),distinctPlans=len(plans),excludedFormats=len(threeColor),**stats,failed=len(failed),minPaid=minpay,minEnough=minenough,maxArm=maxarm,sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (srcpath,inpath)})
for n,data in [('owners-76',out),('unique-plans',plans),('excluded-258',threeColor),('failures',failed),('summary',summary)]:
 (P/f'FA-ThreeShiftTwoColor-{n}.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
print(json.dumps(summary,indent=2))
