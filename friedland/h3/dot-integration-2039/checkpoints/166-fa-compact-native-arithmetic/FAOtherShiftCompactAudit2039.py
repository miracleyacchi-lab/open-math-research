#!/usr/bin/env python3
"""Arithmetic-only compact decoder & receiver check of the previously
computed 869 native h=2,s≠2 actual integer packet plans. No new search.
Every true group has the exact two consecutive cyclic destinations.
Does not imply the currently verified two-shift geometry generalizes.
"""
import csv,json,hashlib,collections
from pathlib import Path
P=Path(__file__).resolve().parent
srcpath=P/'FA-Hall738-paper-candidates.tsv';inpath=P/'FA-HallTwo-other-shifts-packets.tsv'
source={}
for x in srcpath.read_text().splitlines()[1:]:
 p=json.loads(x.split('\t')[-1]);source[(p['a'],p['b'],p['c'],p['r'])]=p
seen={};out=[];failed=[];stats=collections.Counter();minpay=None;minenough=None;maxD=0
for row in list(csv.reader(inpath.open(),delimiter='\t'))[1:]:
 a,b,c,r,s,H=map(int,row[:6]);src=source[(a,b,c,r)];assert src['nativeCells'] and src['h']==2 and src['s']==s and s!=2
 owners=json.loads(row[6]);assert len(owners)==a
 Mlist=[];Dlist=[];Glist=[];compact=[];pref=0
 for i,q in enumerate(owners):
  d,M,y,lA,lB,A,B=q['d'],q['M'],q['y'],q['lA'],q['lB'],q['A'],q['B'];S=q['special']
  assert i==q['owner'] and d==src['d'][i] and M==src['M'][i] and q['destA']==(i+s)%a and q['destB']==(i+s+1)%a
  assert lA==src['ell'][(i+s)%a] and lB==src['ell'][(i+s+1)%a]
  pref+=src['S'][i]-src['Z'][(i+s)%a];assert y==pref+H
  if S is None:p=tail=mask=0
  else:p,tail,mask=S['p'],S['q'],int(S['mask']);assert S['k']==p-tail
  key=(d,M,max([p,*A]),max([p,*B]),y,tuple(A),tuple(B),p,tail,mask)
  if key not in seen:seen[key]=len(seen)
  compact.append([seen[key],lA,lB])
  groups=[]
  def add(n,k,t,mask):
   bl=[sum((mask>>h)&1 for h in range(min(j,d)))+max(0,d-j)*((mask>>j)&1 if j<d else 0) for j in range(k)]
   bl.extend(sum((mask>>(d+h))&1 for h in range(j))+(d-j)*((mask>>(d+j))&1) for j in range(t))
   assert len(bl)==n and all(0<=x<=d for x in bl)
   groups.append((n,[d-x for x in bl],bl))
  for n in A:add(n,n,0,0)
  for n in B:add(n,n,0,(1<<d)-1)
  if p:add(p,p-tail,tail,mask)
  assert sum(x[0] for x in groups)==M and sum(sum(x[2]) for x in groups)==y
  Mlist.append(M);Dlist.append(d);Glist.append(groups);stats['owners']+=1
 assert pref==0 and sum(Mlist)==r
 maxArm=[];paid=[];room=[]
 for g in range(a):
  active=[];ell=src['ell'][g];K=src['K'][g];Z=src['Z'][g];N=src['N'][g];assert N==r-Mlist[g]-Mlist[(g-1)%a]
  for i,side in [((g-s-1)%a,2),((g-s)%a,1)]:
   for n,A,B in Glist[i]:
    ar=A if side==1 else B
    if any(ar): active.append((n,ar,Dlist[i]));assert n<=ell and i not in (g,(g-1)%a)
  res=sum(x[0] for x in active);z=sum(sum(x[1]) for x in active);assert z==Z
  dmax=max((d for _,_,d in active),default=0);actual=max((v for _,ar,_ in active for v in ar),default=0);assert actual<=dmax
  pay=K*ell-res-Z-(ell-1)*dmax;en=N+Z-K*ell
  if not (pay>=0 and en>=0 and Mlist[g]+Mlist[(g-1)%a]<=c and all(K<=m for m in Mlist)):
   failed.append(dict(key=[a,b,c,r,s],g=g,pay=pay,enough=en))
  maxArm.append(dmax);paid.append(pay);room.append(en);stats['receivers']+=1;minpay=pay if minpay is None else min(minpay,pay);minenough=en if minenough is None else min(minenough,en);maxD=max(maxD,dmax)
 out.append(dict(a=a,b=b,c=c,r=r,s=s,H=H,plans=compact,maxArm=maxArm,paidSlack=paid,enoughSlack=room))
plans=[None]*len(seen)
for k,i in seen.items():plans[i]=k
summary=dict(formats=len(out),distinctPlans=len(plans),**stats,failures=len(failed),minPaid=minpay,minEnough=minenough,maxArm=maxD,inputs={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (srcpath,inpath)},status='Arithmetic replay ONLY; original guard/uniform shifted actual proof not established here.')
(P/'FA-OtherShift-compact-owners-869.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
(P/'FA-OtherShift-unique-plans.json').write_text(json.dumps(plans,separators=(',',':'))+'\n')
(P/'FA-OtherShift-compact-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
(P/'FA-OtherShift-compact-failures.json').write_text(json.dumps(failed,indent=2)+'\n')
print(json.dumps(summary,indent=2))
