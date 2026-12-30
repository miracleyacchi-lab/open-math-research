"""Exact new marked receiver shared-top coordinate allocation.
Uses one shared actual top row0 (NOT target mark owner row1).
The special group has row1 in its UNIQUE support, so its true private
DX reaches the actual target marked column; no shared motion.
No rank generation/search; only the prior unresolved arithmetic keys.
"""
import json,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
src=D/"QRDistinctGroupRemaining2039.json"
L=[z for z in json.loads(src.read_text()) if not z['p'][-1]]
def ceil(a,b):return -(-a//b)
def allocate(a,k,n,H,m,G):
 q=max(1,ceil(G,m));q0=1 if m==1 else max(1,ceil(G+1-a,m-1))
 assert k>=2
 def goodD(d):
  if d==0:return True
  if d==1:return G<=a*m-1
  return max(q0,2)+q+(d-2)*max(q,2)<=a+d-1
 cap=max(d for d in range(k+1) if goodD(d))
 # Monotone across d in the used initial interval.
 assert all(goodD(d) for d in range(cap+1))
 total=k*n-H
 if total<0 or total>n*cap:return
 cols=[]
 for col in range(n):
  d=min(cap,total);total-=d
  if d==0:cols.append([]);continue
  # special group0 contains unique owner1; one nonspecial group1
  # may have empty unique support; every other group starts at1.
  if d==1:
   es=[a];tops=[k-1]
  else:
   es=[max(q0,2),q]+[max(q,2)]*(d-2)
   es[0]+=a+d-1-sum(es)
   tops=[1,0]+[1]*(d-2);need=k-d
   for j in range(d):
    v=min(need,es[j]-1-tops[j])
    assert v>=0
    tops[j]+=v;need-=v
   assert need==0
  assert sum(es)==a+d-1 and sum(tops)==k-1 and tops[0]>=1
  topseq=list(range(1,k)) # never owner0 shared here
  nTop=nBot=0;gs=[]
  for j,e in enumerate(es):
   bottom=e-1-tops[j]
   assert bottom>=0
   rows=list(range(k+nBot,k+nBot+bottom));nBot+=bottom
   top=topseq[nTop:nTop+tops[j]];nTop+=tops[j]
   if j==0:assert 1 in top
   else:assert 1 not in top
   good={(i,v) for i in rows+top+[0] for v in range(m)}
   if 1 in top:good|={(i,0) for i in range(a)}
   assert len(good-{(1,0)})>=G
   gs.append({"bottom":rows,"topUnique":top,"topShared":0,"markedCol":False,
      "goodSizeBeyondFixed":len(good-{(1,0)})})
  assert nTop==k-1 and nBot==a-k
  cols.append(gs)
 assert total==0
 return cols
def plan(p):
 a,k,n,H,s,m,G,t,same=p
 if not t:return
 if not s:cols=allocate(a,k,n,H,m,G)
 else:
  for H0 in range(k-1,min(a-1,H)+1):
   z=a-H0-1
   if z and G>2*m:continue
   cols=allocate(a,k,n-1,H-H0,m,G)
   if cols is not None:
    cols=[[{"bottom":[i],"topUnique":[],"topShared":None,"markedCol":True,"goodSizeBeyondFixed":2*m}
           for i in range(k,k+z)]]+cols
    break
  else:return
 if cols is None:return
 assert len(cols)==n and sum(map(len,cols))+(a-k)*(n-s)==a*n-H-s
 return {"mode":"sharedMarkedReceiver","columns":cols}
out=[];left=[]
for z in L:
 x=plan(z['p'])
 if x:out.append({"p":z["p"],"index":z["index"],**x})
 else:left.append(z)
assert len(out)==18
p=D/"QRSharedTopMarkedTargetPlans2039.json"
p.write_text(json.dumps(out,separators=(',',':'))+'\n')
summary={"status":"New exact structural allocation only; same original generic evidence soundness pending",
 "priorResidual":len(L),"additional":len(out),"remaining":len(left),
 "markedSource":sum(z['p'][4] for z in out),"unmarkedSource":sum(1-z['p'][4] for z in out),
 "projectedColumnsSaved":sum(z["columns"] for z in L if z["index"] in {v["index"] for v in out}),
 "data_sha256":hashlib.sha256(p.read_bytes()).hexdigest()}
(D/"QRSharedTopMarkedTargetSummary2039.json").write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
