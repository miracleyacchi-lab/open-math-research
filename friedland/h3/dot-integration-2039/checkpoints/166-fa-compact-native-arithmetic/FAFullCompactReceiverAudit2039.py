#!/usr/bin/env python3
"""Arithmetic-only replay of already frozen compact V24 owner plans.
No plan generation/search, no rank, no original FA guard classification.
Emit per-receiver maxArm witnesses for RawOwnerPlan.numericOK interface.
Reuses exact actual group weight formula from FullPacketSeatPlan2039.py.
"""
from pathlib import Path
import json,hashlib,collections
P=Path(__file__).resolve().parent
paths=[P/'FA-Packet34-format-owners.json',P/'FA-Packet34-unique-plans.json',P/'FA-Hall738-paper-candidates.tsv']
fmt=json.loads(paths[0].read_text()); plans=json.loads(paths[1].read_text())
key=lambda x:tuple(x[k] for k in ('a','b','c','r'))
need={key(x) for x in fmt}; src={}
with paths[2].open() as f:
 next(f)
 for row in f:
  v=json.loads(row.rstrip('\n').split('\t')[-1]);q=key(v)
  if q in need and q not in src: src[q]=v
assert len(src)==len(fmt)==1451
out=[];stats=collections.Counter();min_paid=min_paid_cons=min_enough=None;max_seen=0
failed=[]
for q in fmt:
 a,b,c,r=key(q);v=src[key(q)];assert v['nativeCells'] and v['h']==v['s']==2
 Y=[];pref=0;Mlist=[];Dlist=[];groups=[]
 for i,(idx,ellA,ellB) in enumerate(q['plans']):
  d,M,ea,eb,y,A,B,p,tail,mask=plans[idx];assert M==v['M'][i] and d==v['d'][i]
  assert ellA==v['ell'][(i+2)%a] and ellB==v['ell'][(i+3)%a]
  pref+=v['S'][i]-v['Z'][(i+2)%a];assert y==pref+q['H']
  G=[]
  def add(length,k,tail,bits):
   db=[sum((bits>>h)&1 for h in range(min(j,d)))+max(0,d-j)*((bits>>j)&1 if j<d else 0) for j in range(k)]
   db.extend(sum((bits>>(d+h))&1 for h in range(j))+(d-j)*((bits>>(d+j))&1) for j in range(tail))
   assert len(db)==length and all(0<=x<=d for x in db)
   G.append((length,[d-x for x in db],db))
  for m in A:add(m,m,0,0)
  for m in B:add(m,m,0,(1<<d)-1)
  if p:add(p,p-tail,tail,mask)
  assert sum(x[0] for x in G)==M and sum(sum(x[2]) for x in G)==y and sum(sum(x[1]) for x in G)==d*M-y
  Mlist.append(M);Dlist.append(d);groups.append(G);Y.append(y);stats['owners']+=1
 assert len(Mlist)==a and sum(Mlist)==r and pref==0
 actual=[];conservative=[];chosen=[];p_slack=[];e_slack=[]
 for g in range(a):
  K=v['K'][g];ell=v['ell'][g]; Z=v['Z'][g];N=v['N'][g];
  assert N==r-Mlist[g]-Mlist[(g-1)%a]
  active=[]
  for i,side in [((g-3)%a,2),((g-2)%a,1)]:
   for h in groups[i]:
    if any(h[side]):active.append((h[0],h[side],Dlist[i]));assert h[0]<=ell
  res=sum(x[0] for x in active);arms=sum(sum(x[1]) for x in active)
  assert arms==Z
  ma=max((z for _,arr,_ in active for z in arr),default=0);co=max((d for _,_,d in active),default=0)
  assert ma<=co
  fixed=Mlist[g]+Mlist[(g-1)%a]<=c;sizes=all(K<=m for m in Mlist)
  pay=K*ell-res-arms-(ell-1)*ma;payco=K*ell-res-arms-(ell-1)*co;en=N+arms-K*ell
  if not(fixed and sizes and pay>=0 and en>=0): failed.append(dict(key=key(q),g=g,fixed=fixed,sizes=sizes,pay=pay,enough=en))
  stats['receivers']+=1;stats['conservativeValid']+=int(payco>=0);stats['actualTighter']+=int(ma<co)
  ma0=co if payco>=0 else ma
  chosen.append(ma0);actual.append(ma);conservative.append(co);p_slack.append(K*ell-res-arms-(ell-1)*ma0);e_slack.append(en)
  min_paid=pay if min_paid is None else min(min_paid,pay);min_paid_cons=payco if min_paid_cons is None else min(min_paid_cons,payco);min_enough=en if min_enough is None else min(min_enough,en);max_seen=max(max_seen,ma0)
 out.append(dict(a=a,b=b,c=c,r=r,H=q['H'],maxArm=chosen,actualMaxArm=actual,conservativeMaxArm=conservative,paidSlack=p_slack,enoughSlack=e_slack))
summary=dict(status='arithmetic-only on previous candidate 1451; no GridSpan/true membership claim',formats=len(out),**stats,failed=len(failed),minPaidActual=min_paid,minPaidConservative=min_paid_cons,minEnough=min_enough,maxChosenArm=max_seen,sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in paths})
(P/'FA-CompactReceiverMaxArm-1451.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
(P/'FA-CompactReceiverMaxArm-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
(P/'FA-CompactReceiverMaxArm-failures.json').write_text(json.dumps(failed,indent=2)+'\n')
print(json.dumps(summary,indent=2))
