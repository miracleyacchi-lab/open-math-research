#!/usr/bin/env python3
"""Replay original existing S2(3) and signed-flex literal seat assignments.
No new packet search/rank computation. Each packet keeps actual d,k,q,mask
and original target seat injection for A and B. Independently verify all
finite physical owner lengths and receiver direct load/enough conditions."""
from pathlib import Path
import json,hashlib,csv,collections
W=Path(__file__).resolve().parent;P=W.parent/'h3-dot-fa-window'
inputfiles=sorted(P.glob('FA-S2pack-*-positive.tsv'))+[P/'FA-S2flex-0-53-positive.json']
source=[]
for f in inputfiles[:-1]:
 for line in f.read_text().splitlines()[1:]:
  t=line.split('\t');a,b,c,r=map(int,t[:4]);p=json.loads(t[-1])
  source.append((a,b,c,r,p['s'],p['plans'],p['receiver'],'ordinary'))
for p in json.loads(inputfiles[-1].read_text()):
 a,b,c,r=p['v'][:4]
 source.append((a,b,c,r,p['s'],p['ps'],p['receivers'],'signed-flex'))
rows=[];seen={};stats=collections.Counter();minPay=None;minEnough=None
for a,b,c,r,s,pl,recv,mode in source:
 M=[(i+1)*r//a-i*r//a for i in range(a)];d=[M[i]+M[(i+1)%a]-b for i in range(a)]
 E=[c-M[g]-M[(g-1)%a] for g in range(a)];K=[b-m for m in M]
 N=[r-M[g]-M[(g-1)%a] for g in range(a)]
 assert len(pl)==a and len(recv)==a and sum(M)==r
 assert all(0<=m<=b for m in M) and min(d)>=1 and min(E)>=0 and min(K)>=0
 assert all(K[g]<=m for g in range(a) for m in M)
 assert 2<=s<=a-2
 G=[]
 for i,p in enumerate(pl):
  own=[]
  for t,g in enumerate(p['groups']):
   n,k,q,mask=g['p'],g['k'],g['q'],int(g['mask'])
   assert n==k+q and k>=d[i]+1 and 0<=q<=d[i]
   A=(i+s)%a;B=(i+s+1)%a
   assert A not in(i,(i+1)%a) and B not in(i,(i+1)%a) and A!=B
   sb=[sum((mask>>j)&1 for j in range(min(v,d[i])))+((d[i]-v)*((mask>>v)&1) if v<d[i] else 0) for v in range(k)]
   sb+=[sum((mask>>(d[i]+j))&1 for j in range(v))+(d[i]-v)*((mask>>(d[i]+v))&1) for v in range(q)]
   sa=[d[i]-z for z in sb]
   assert len(sb)==n and min(sa+sb)>=0 and (sa,sb)==(p['toA'][t],p['toB'][t])
   w=[k+d[i]-1-2*j for j in range(d[i])]+[d[i]+q-1-2*j for j in range(q)]
   assert sum(sb)==sum(x for j,x in enumerate(w) if mask>>j&1)
   own.append((n,k,q,mask,sa,sb,[None]*n,[None]*n))
  assert sum(g[0] for g in own)==M[i]
  G.append(own)
 # Read exact original anti-sorted seat indices, keeping same source owner and same packet.
 for z in recv:
  g=z['g'];assert 0<=g<a
  for x in z['seats']:
   side=x['who'];assert side in(0,1)
   i=(g-s-(1-side))%a;j=x['group'];gg=G[i][j]
   ar=gg[5-side];seats=gg[7-side]
   assert any(ar) and gg[0]<=E[g]
   for v,t,w in x['assignment']:
    assert 0<=v<gg[0] and 0<=t<E[g] and seats[v] is None and w==1+ar[v]
    seats[v]=t
 # Independent recomputation across all actual packets and all recipients.
 load=[[0]*e for e in E];sent=[0]*a;res=[0]*a;ma=[0]*a
 packed=[]
 for i,own in enumerate(G):
  out=[]
  for n,k,q,mask,sa,sb,aa,bb in own:
   for j,(ar,vv) in enumerate([(sa,aa),(sb,bb)]):
    g=(i+s+j)%a
    if not any(ar):
     assert all(x is None for x in vv)
     vv[:]=[0]*n
    else:
     assert all(x is not None for x in vv) and len(set(vv))==n and n<=E[g]
     for v,w in zip(vv,ar):load[g][v]+=1+w
     sent[g]+=sum(ar);res[g]+=n;ma[g]=max(ma[g],max(ar))
   out.append((n,k,q,mask,tuple(aa),tuple(bb)))
  key=(d[i],M[i],tuple(out));seen.setdefault(key,len(seen));packed.append(seen[key])
 for z in recv:
  g=z['g'];assert load[g]==z['loads']
  assert all(x<=K[g] for x in load[g]);assert K[g]*E[g]<=N[g]+sent[g]
  assert sum(load[g])==res[g]+sent[g] and res[g]<=N[g]
  empty=K[g]*E[g]-sum(load[g]);assert empty<=N[g]-res[g]
  if mode=='signed-flex':assert res[g]==z['res'] and empty==z['empty'] and N[g]==z['N']
  else:assert res[g]<=N[g] and sent[g]==z['paid']
  pay=min((K[g]-x for x in load[g]),default=K[g]);en=N[g]+sent[g]-K[g]*E[g]
  minPay=pay if minPay is None else min(minPay,pay);minEnough=en if minEnough is None else min(minEnough,en)
  stats['receivers']+=1
 rows.append(dict(a=a,b=b,c=c,r=r,s=s,plans=packed,maxArm=ma,mode=mode))
 stats[mode]+=1;stats['owners']+=a;stats['groups']+=sum(len(x) for x in G)
plans=[None]*len(seen)
for x,i in seen.items():plans[i]=x
summary=dict(status='Exact arithmetic direct-seat candidate replay only; no actual grid or true FA claim',formats=len(rows),distinctPlans=len(plans),**stats,minCellSlack=minPay,minEnoughSlack=minEnough,inputs={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in inputfiles})
for name,v in [('rows',rows),('plans',plans),('summary',summary)]:
 (W/f'FA-S2DirectCompact-{name}.json').write_text(json.dumps(v,separators=(',',':'))+'\n')
print(json.dumps(summary,indent=2))
