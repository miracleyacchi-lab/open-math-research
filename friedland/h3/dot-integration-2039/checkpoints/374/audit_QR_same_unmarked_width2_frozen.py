"""Independent literal frozen allocation audit only. No rank/search.
Run with parent-approved source directory argument; validates exact 15 supplied keys/plans.
"""
import json,hashlib,sys
from pathlib import Path
D=Path(sys.argv[1]);plan=D/'QRSameUnmarkedTwoColumnPlan2039.json';roots=D/'QRDistinctGroupRemaining2039.json'
assert hashlib.sha256(plan.read_bytes()).hexdigest()=='99ae651eaaf1a7759cf343f66af7a580640d372e2a6aef4ebf0d4a8335b4213c'
assert hashlib.sha256(roots.read_bytes()).hexdigest()=='93bebdcdbb120192234b2054968fa9c364b33291b89132160dd78ae8926a25f1'
P=json.loads(plan.read_text()); original=json.loads(roots.read_text())
K={z['index']:tuple(z['p']) for z in original if z['p'][-1] and z['p'][2]==2 and z['p'][4]==0}
assert len(K)==len(P)==15 and {z['index'] for z in P}==set(K)
for z in P:
 a,k,n,H,s,m,G,t,same=z['p'];assert tuple(z['p'])==K[z['index']]
 assert 2<=k<=a and n==m==2 and s==t==0 and same==1 and H==G
 cs=z['columns'];assert len(cs)==2 and sum(c['height'] for c in cs)==H
 assert sum(len(c['groups']) for c in cs)+n*(a-k)==n*a-H
 sl=[]
 for u,c in enumerate(cs):
  h=c['height'];gs=c['groups'];assert 0<=h<=k and len(gs)==k-h
  su=[g['support'] for g in gs];bu=[g['assignedBottom'] for g in gs]
  if gs:
   assert all(su) and sorted(v for S in su for v in S)==list(range(k))
   assert sorted(v for S in bu for v in S)==list(range(k,a))
  else:
   assert h==k and not su and not bu
  other=cs[1-u];oth=[set(q['support']) for q in other['groups']]
  for g in gs:
   S=set(g['support']);rr=len(S)-sum(T<=S for T in oth)
   assert rr==g['projectedTopRank'] and 0<=rr<=other['height'] and g['otherHeight']==other['height']
   assert len(g['assignedBottom'])+rr>=other['height']
  sl.append(min((len(g['assignedBottom'])+g['projectedTopRank']-other['height'] for g in gs),default=0))
 print(z['index'],(a,k,H),tuple(c['height'] for c in cs),'min-slacks',tuple(sl),'groups',sum(len(c['groups']) for c in cs))
print('All 15 frozen exact original key partitions/capacity inequalities pass. No matrix rank or search.')
