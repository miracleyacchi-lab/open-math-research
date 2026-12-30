"""Produce explicit finite structural availability witnesses per actual source group.
Replays only original coordinate-incidence and complement gates. No rank,
matrix elimination, inverse, seed search, or proof acceptance.
"""
import json, hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
f=D/"QRDistinctGroupPlan2039.json"
plans=json.loads(f.read_text())
prior=json.loads((D/"QRGroupAvailableReplay2039.json").read_text())
assert len(plans)==506
out=[];counts={"formats":0,"groups":0,"goodCells":0,"assigned":0,"privateRow":0,"leaderLast":0,"privateTargetCol":0}
for z in plans:
 a,k,n,H,s,m,G,t,same=z['p']
 assert not same and 2<=k<=a and n>0 and m>0 and s in [0,1] and t in [0,1] and n-s>0 and 1<a
 Us=[(i,j) for i in range(k,a) for j in range(s,n)]
 # Every private label is its actual type and finite coordinate:
 # side0=(top row,nonmarked source col), side1=(bottom row,marked col).
 P=[(i,j,i,(0,i,j-s)) for i in range(k) for j in range(s,n)] + [(i,0,0,(1,i-k,0)) for i in range(k,a) if s]
 assignment={u:None for u in Us}
 groups=[]
 for j,gs in enumerate(z['columns']):
  for g in gs:
   idx=len(groups)
   if g['markedCol']:
    assert j==0 and s==1 and len(g['bottom'])==1 and g['bottom'][0]>=k
    sup=set(g['bottom']); rows=sup|{0}
   else:
    assert j>=s
    sup=set(g['topUnique'])|({g['topShared']} if g['topShared'] is not None else set())
    assert all(0<=i<k for i in sup)
    for i in g['bottom']:
     assert assignment[i,j] is None
     assignment[i,j]=idx
    rows=sup|set(g['bottom'])
   good={(i,v) for i in rows for v in range(m)}
   if t and 1 in g['topUnique']:good|={(i,0) for i in range(a)}
   groups.append({"col":j,"support":sup,"good":good})
 ng=len(groups)
 assert len(Us)+ng==a*n-H-s
 for u,g in assignment.items():
  if g is not None:assert groups[g]['col']==u[1]
  for i0,h in enumerate(groups):
   if u[1]==h['col']:assert u[0] not in h['support']
 unique={}
 for i,j,owner,label in P:
  who=[g for g,h in enumerate(groups) if i in h['support'] and j==h['col']]
  if len(who)==1:unique[label]=who[0]
 groupData=[]
 for g,h in enumerate(groups):
  assigned=[None]*a;private=[None]*a;last=[False]*a;target=None
  for idx,(i,j) in enumerate(Us):
   if assignment[i,j]==g:
    assert assigned[i] is None
    assigned[i]=idx
  for i,j,owner,label in P:
   if unique.get(label)==g:
    if private[owner] is None:private[owner]=label
    if t and owner==1 and target is None:target=label
  # No unnecessary checks on rows already covered; only one last
  # support coordinate needs the actual ordinary leader derivative.
  for i in sorted(h['support']):
   if assigned[i] is None and private[i] is None and all(private[j] is not None for j in h['support']-{i}):last[i]=True
  # Replay every chosen evidence entry, independent of branch coverage.
  for i,u in enumerate(assigned):
   if u is not None:
    assert assignment[Us[u]]==g and Us[u][0]==i
  for i,label in enumerate(private):
   if label is not None:
    pp=next(z for z in P if z[3]==label)
    assert pp[2]==i and unique[label]==g
  for i,b in enumerate(last):
   if b:
    assert i in h['support'] and all(private[j] is not None for j in h['support']-{i})
  if target is not None:
   pp=next(z for z in P if z[3]==target);assert t and pp[2]==1 and unique[target]==g
  for i,j in h['good']:
   if assigned[i] is not None:kind="assigned"
   elif private[i] is not None:kind="privateRow"
   elif last[i]:kind="leaderLast"
   elif j==0 and target is not None:kind="privateTargetCol"
   else:raise AssertionError((z["index"],g,i,j))
   counts[kind]+=1;counts["goodCells"]+=1
  assert a*m-len(h['good']|({(1,0)} if t else set()))<=a*m-G-t
  groupData.append({"col":h["col"],"supportMask":sum(1<<i for i in h["support"]),
    "goodMask":sum(1<<(i*m+j) for i,j in h["good"]),
    "assigned":assigned,"privateRow":private,"lastRow":last,"targetPrivate":target})
  counts["groups"]+=1
 counts["formats"]+=1
 out.append({"bankIndex":z["index"],"p":z["p"],"groupCount":ng,"assign":[assignment[u] for u in Us],"groups":groupData})
assert counts["formats"]==prior["counts"]["rows"]==506
for x in ("groups","goodCells","assigned","privateRow","leaderLast","privateTargetCol"):
 assert counts[x]==prior["counts"][x],(x,counts[x],prior["counts"][x])
p=D/"QRGroupPlanEvidence2039.json"
p.write_text(json.dumps(out,separators=(',',':'))+'\n')
summary={"status":"Exact explicit structural witness data; Lean verification pending; no rank scan",
 "input_sha256":hashlib.sha256(f.read_bytes()).hexdigest(),
 "data_sha256":hashlib.sha256(p.read_bytes()).hexdigest(), "counts":counts,
 "maxGroups":max(z["groupCount"] for z in out),
 "maxFree":max(len(z["assign"]) for z in out),
 "maxA":max(z["p"][0] for z in out)}
(D/"QRGroupPlanEvidenceSummary2039.json").write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
