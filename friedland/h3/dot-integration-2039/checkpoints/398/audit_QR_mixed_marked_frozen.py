"""Independent audit of supplied mixed-marked coefficient/capacity plans.
No rank, no allocation search, no geometric matrix evaluation.
"""
import json,hashlib,sys,collections
from pathlib import Path
D=Path(sys.argv[1]);p=D/'QRMixedMarkedColumnPlan2039.json';r=D/'QRDistinctGroupRemaining2039.json';s=D/'QRSharedTopMarkedTargetPlans2039.json'
for f,h in [(p,'d69fca0c4f41ff8bd18e5aa292ee80fc56eafed9d5f350bd6c91f89a9696515a'),(r,'93bebdcdbb120192234b2054968fa9c364b33291b89132160dd78ae8926a25f1'),(s,'a4635a0b82719365760417883d13f6e35f28b72614ef2295b806b24d4ec2a6b5')]:
 assert hashlib.sha256(f.read_bytes()).hexdigest()==h
P=json.loads(p.read_text());R={z['index']:tuple(z['p']) for z in json.loads(r.read_text())};prior={z['index'] for z in json.loads(s.read_text())}
assert len(P)==13 and len({z['index'] for z in P})==13
stats=collections.Counter()
for z in P:
 a,k,n,H,sm,m,G,t,same=z['p'];idx=z['index'];assert tuple(z['p'])==R[idx] and idx not in prior
 assert 2<=k<=a and n>=2 and m>=1 and sm==1 and t in (0,1) and same==0 and z['sourceMarkedColumnOrdinary']==0
 shared=2 if t else 1;assert shared<k and 1<=z['mixedCol']<n
 gs=z['groups'];assert any(g['mixed'] for g in gs)
 assert len(gs)+(a-k)*(n-1)==a*n-H-1
 assert sum(k-len([g for g in gs if g['col']==h]) for h in range(1,n))+(a-1)==H
 assert all(1<=g['col']<n and g['shared']==shared for g in gs)
 q=a*m-G-t;assert q>=0
 for h in range(1,n):
  hs=[g for g in gs if g['col']==h];assert len(hs)<=k
  if hs:
   assert sum(not g['topUnique'] for g in hs)<=1
   assert sorted(w for g in hs for w in g['topUnique'])==[w for w in range(k) if w!=shared]
   assert sorted(i for g in hs for i in g['bottom'])==list(range(k,a))
  for g in hs:
   if g['mixed']:
    assert h==z['mixedCol'] and 0 not in g['topUnique'] and g['bottom']
 # Analytic projected coefficient supports on every actual private cell.
 # For a top private cell (w,h>=1) coefficient 1 on exactly the groups
 # with that same h and w in unique/shared top support. Shared can couple;
 # only unit-support cells are used. Marked bottom cell (i,0) coefficient
 # +1 on mixed leaders assigned i, unique by same-column bottom partition.
 units={}
 for h in range(1,n):
  for w in range(k):
   hits=[j for j,g in enumerate(gs) if g['col']==h and (w in g['topUnique'] or w==shared)]
   if len(hits)==1:units[(w,h,w)]=hits[0]
 for i in range(k,a):
  hits=[j for j,g in enumerate(gs) if g['mixed'] and i in g['bottom']]
  assert len(hits)<=1
  if hits:units[(i,0,0)]=hits[0]
 for j,g in enumerate(gs):
  B=set(g['bottom']);U=set(g['topUnique']);pr={owner for (_,_,owner),v in units.items() if v==j}
  # All unique tops have real unit-label private DY. Mixed owner0 is
  # genuinely accessible via at least one actual assigned bottom sentinel.
  assert U<=pr
  if g['mixed']:
   assert any(units.get((i,0,0))==j for i in B) and 0 in pr and 0 not in U and shared!=0
  # Shared e_shared is leader DY + assigned ordinary DY - unique private DY.
  # Nonleaders and private controls are group-unit; shared coupled private unused.
  rows=B|U|{shared}|({0} if g['mixed'] else set())
  assert len(rows)==len(B)+len(U)+1+int(g['mixed'])
  special=bool(t and 1 in U)
  if special:assert any(owner==1 and v==j for (_,_,owner),v in units.items())
  good={(w,v) for w in rows for v in range(m)}
  if special:good|={(w,0) for w in range(a)}
  assert good=={tuple(x) for x in g['good']} and len(good)==len(g['good'])
  fixed={(1,0)} if t else set()
  assert a*m-len(good|fixed)<=q
  stats['groups']+=1;stats['good']+=len(good);stats['mixed']+=int(g['mixed'])
  stats['special']+=int(special)
 print(idx,tuple(z['p']), 'groups',len(gs),'mixed',sum(g['mixed'] for g in gs),'good',sum(len(g['good']) for g in gs))
 stats['marked_target' if t else 'unmarked_target']+=1
print('All 13 frozen physical-label/capacity plans PASS.',dict(stats),'No rank or search.')
assert stats['groups']==142 and stats['good']==1537 and stats['marked_target']==4 and stats['unmarked_target']==9
