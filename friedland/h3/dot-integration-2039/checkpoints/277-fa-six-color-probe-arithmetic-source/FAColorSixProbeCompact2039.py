#!/usr/bin/env python3
"""Six remaining actual original arbitrary-color plan records. Verify
literal per-receiver binary-probe arithmetic equals exact original
multi-color slot counts, independent of geometric source. No rank search."""
from pathlib import Path
import json,hashlib
W=Path(__file__).resolve().parent;C=W.parent/'h3-dot-fa-window'
paths=[C/'FA-ThreeShiftAllColor-owners-334.json',C/'FA-ThreeShiftAllColor-unique-plans.json',W/'FA-ThreeColorRepartition-failures.json',W/'FA-SignedHallOnly-actual-plans.json',W/'FA-SignedHallTwoColor-fails.json']
nr,nd,nf,sr,sf=[json.loads(p.read_text()) for p in paths]
key=lambda r:[r[k] for k in ('a','b','c','r','s')]
source=[]
for f in nf:
  row=next(r for r in nr if key(r)==f['key'])
  data=[nd[i] for i in row['plans']];source.append((row,data))
for f in sf:
  row=next(r for r in sr if key(r)==f['key'][:5])
  data=[[d,m,g] for d,m,g in zip(row['d'],row['M'],row['groups'])];source.append((row,data))
assert len(source)==6
seen={};rows=[]
def arms(dd,k,q,bits):
 return [sum((bits>>j)&1 for j in range(min(v,dd)))+((dd-v)*((bits>>v)&1) if v<dd else 0) for v in range(k)]+[sum((bits>>(dd+j))&1 for j in range(v))+(dd-v)*((bits>>(dd+v))&1) for v in range(q)]
for row,data in source:
 a,b,c,r,s=key(row);assert a>=4 and 2<=s and s+2<a
 M=[m for d,m,g in data];d=[d for d,m,g in data]
 assert sum(M)==r and all(d[i]==M[i]+M[(i+1)%a]-b for i in range(a))
 E=[c-M[i]-M[(i-1)%a] for i in range(a)];K=[b-m for m in M];N=[r-M[i]-M[(i-1)%a] for i in range(a)]
 idx=[]
 for i,(dd,m,G) in enumerate(data):
  assert sum(g[0] for g in G)==m
  key0=(dd,m,tuple((n,k,q,tuple(col)) for n,k,q,col in G));seen.setdefault(key0,len(seen));idx.append(seen[key0])
 for x in range(a):
  res=sent=0
  for i,(dd,m,G) in enumerate(data):
   alt=(i+3)%a if (i+2)%a==x else (i+2)%a
   vb=x if x not in(i,(i+1)%a) else (i+2)%a
   assert alt not in(i,(i+1)%a,x) and vb not in(i,(i+1)%a)
   for n,k,q,col in G:
    assert n==k+q and k>=dd+1 and 0<=q<=dd and len(col)==dd+q and max(col)<3 and min(col)>=0
    bits=sum(1<<j for j,o in enumerate(col) if (i+s+o)%a==x)
    B=arms(dd,k,q,bits)
    probe=[int(alt==x)*(dd-y)+int(vb==x)*y for y in B]
    # Independent per-position colored arms via weight incidence, not bit formula.
    expected=[]
    for v in range(k):
     expected.append(sum((1 if j<v else dd-j if j==v else 0) for j in range(dd) if (i+s+col[j])%a==x))
    for v in range(q):
     expected.append(sum((1 if j<v else dd-j if j==v else 0) for j in range(q) if (i+s+col[dd+j])%a==x))
    assert probe==expected
    if any(probe):res+=n;sent+=sum(probe);assert n<=E[x] and max(probe)<=row['maxArm'][x]
  assert M[x]+M[(x-1)%a]<=c and K[x]<=min(M)
  paid=K[x]*E[x]-res-sent-(E[x]-1)*row['maxArm'][x]
  enough=N[x]+sent-K[x]*E[x]
  assert paid>=0 and enough>=0 and enough==row.get('enoughSlack',row.get('enough'))[x]
 rows.append(dict(a=a,b=b,c=c,r=r,s=s,plans=idx,maxArm=row['maxArm']))
plans=[None]*len(seen)
for k,i in seen.items():plans[i]=k
summary=dict(status='Exact arithmetic six original colored-probe records, no actual rank or guard membership',rows=len(rows),distinctPlans=len(plans),inputs={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in paths})
for n,v in [('rows',rows),('plans',plans),('summary',summary)]:
 (W/f'FA-ColorSixProbe-{n}.json').write_text(json.dumps(v,separators=(',',':'))+'\n')
print(json.dumps(summary,indent=2))
