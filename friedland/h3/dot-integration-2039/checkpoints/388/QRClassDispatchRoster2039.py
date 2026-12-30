"""Compact true layout class coverage for the exact 596 literal keys.
Per-format original class shape + count and raw same/distinct bank keys,
not per-instance matrix rank. No new rank scan.
"""
import json,csv,collections,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
root=D.parent
roster=json.loads((D/'QRLayoutRoster5962039.json').read_text())
prior={tuple(z[f] for f in ('a','b','c','r','k')):z for z in json.loads((D/'FA-QR-local-cells.json').read_text())}
bank={}
for idx,z in enumerate(csv.DictReader((root/'h3-dot-parent-restores/H3_V24_Direct1146/numeric/ranksQ.csv').open())):
 p=tuple(map(int,[z[t] for t in ('a','k','n','H','s','m','G','t','same')]))
 assert p not in bank;bank[p]=idx
out=[];matches=0;distinct=0;same=0;used=set()
for z in roster:
 a,b,c,r,k=(z[f] for f in ('a','b','c','r','k'))
 key=(a,b,c,r,k)
 shapes=[];counts=[]
 if key in prior:
  w=prior[key];aa,kk,n,H,l,h,u,v=w['row'];assert (aa,kk)==(a,k)
  shapes=[[n,H,1],[l,h,0],[u,v,0]];counts=[k,w["x"],w["y"]]
  mode="regular"
 else:
  mode="special"
  for p in z["blocks"]:
   sh=[p["width"],p["height"],p["marked"]]
   if sh not in shapes:shapes.append(sh);counts.append(0)
   counts[shapes.index(sh)]+=1
  assert all(sh[2]==1 for sh in shapes) and sum(counts)==k
 assert sum(n*q for (n,H,s),q in zip(shapes,counts))==b
 assert sum(H*q for (n,H,s),q in zip(shapes,counts))==a*b-r
 assert sum((n-s)*q for (n,H,s),q in zip(shapes,counts))==b-k
 assert sum((a*n-H-s)*q for (n,H,s),q in zip(shapes,counts))==r-k
 # Only actual present classes. A distinct pair within one class
 # exists iff count>=2. Cross classes are distinct actual block IDs
 # even if the raw shapes happen to coincide.
 sameMap=[];diffMap=[]
 for i,(n,H,s) in enumerate(shapes):
  if counts[i]:
   p=(a,k,n,H,s,n,H,s,1);idx=bank[p]
   sameMap.append([i,idx]);same+=1;used.add(idx)
   for j,(m,G,t) in enumerate(shapes):
    if counts[j] and (i!=j or counts[i]>=2):
     p=(a,k,n,H,s,m,G,t,0);idx=bank[p]
     diffMap.append([i,j,idx]);distinct+=1;used.add(idx)
 actual={v for row in z["pairBankIndex"] for v in row}
 assert actual=={idx for _,idx in sameMap}|{idx for _,_,idx in diffMap}
 assert sameMap or diffMap
 matches+=len(sameMap)+len(diffMap)
 out.append({**{f:z[f] for f in ('a','b','c','r','t','k','ledger_index','chunk')},
  "mode":mode,"shape":shapes,"count":counts,"same":sameMap,"distinct":diffMap})
assert len(out)==596 and len(used)==804
p=D/'QRClassDispatchRoster2039.json';p.write_text(json.dumps(out,separators=(',',':'))+'\n')
summary={"status":"Exact symbolic class mapping and layout count identities ONLY, no rank/proof acceptance",
 "formats":596,"regular":594,"special":2,"classMatches":matches,"sameClassMatches":same,"distinctClassMatches":distinct,
 "literalOrderedInstancesAvoided":sum(len(z["blocks"])**2 for z in roster),
 "maxClassMatches":max(len(z["same"])+len(z["distinct"]) for z in out),"uniqueBankIndices":len(used),
 "sha256":hashlib.sha256(p.read_bytes()).hexdigest()}
(D/'QRClassDispatchSummary2039.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
