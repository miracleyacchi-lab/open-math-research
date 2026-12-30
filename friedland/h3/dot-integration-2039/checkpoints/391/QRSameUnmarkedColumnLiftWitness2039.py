"""Explicit coordinate-lift witnesses for audited same unmarked width2.
No rank: top support differences and actual target group-sum pivots only.
One sample per source group/other physical column; simultaneous witness
will be from common polynomial surjectivity, not separate final tuples.
"""
import json,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
src=D/'QRSameUnmarkedTwoColumnPlan2039.json'
out=[];count={"keys":0,"crossSamples":0,"liftUnitDifferences":0,"targetSumPivots":0}
for z in json.loads(src.read_text()):
 a,k,n,H,s,m,G,t,same=z['p'];assert n==m==2 and s==t==0 and same
 cols=z["columns"];samples=[]
 for u,col in enumerate(cols):
  v=1-u
  target=cols[v]
  supports=[set(g["support"]) for g in target["groups"]]
  if supports:assert set.union(*supports)==set(range(k)) and sum(map(len,supports))==k
  for gi,g in enumerate(col['groups']):
   S=set(g["support"]);available=set(S);missing=[];pivots=[]
   if supports:
    for j,T in enumerate(supports):
     M=sorted(T-S)
     if M:
      pivot=M[0]
      pivots.append([j,pivot])
      missing.extend(M[1:])
   else:missing=sorted(set(range(k))-S)
   assert len(missing)==g["otherHeight"]-g["projectedTopRank"] or not missing and g["otherHeight"]==g["projectedTopRank"]
   Bs=g["assignedBottom"];assert len(missing)<=len(Bs)
   lift=list(zip(Bs[:len(missing)],missing))
   # Target lift e_i+e_w and own group source bottom e_i;
   # difference gives actual missing coordinate e_w.
   available.update(w for _,w in lift)
   for j,pivot in pivots:
    assert supports[j]-{pivot}<=available
    available.add(pivot)
   assert available==set(range(k))
   samples.append({"sourceCol":u,"sourceGroup":gi,"receiverCol":v,
     "targetBottomLifts":lift,"targetSupportSumPivots":pivots})
   count["crossSamples"]+=1;count["liftUnitDifferences"]+=len(lift);count["targetSumPivots"]+=len(pivots)
 count["keys"]+=1;out.append({"index":z["index"],"p":z["p"],"pairs":samples})
assert count["keys"]==15
p=D/'QRSameUnmarkedColumnLiftWitness2039.json';p.write_text(json.dumps(out,separators=(',',':'))+'\n')
print(count,hashlib.sha256(p.read_bytes()).hexdigest())
