#!/usr/bin/env python3
"""Apply exact previously frozen integer two-color partition recurrence
only to signed42 Hall plan data. Preserve signed demand, original actual
outside counts, all owner and receiver seat conditions. No native repeat."""
from pathlib import Path
import json,functools,collections,hashlib
W=Path(__file__).resolve().parent
oldsolver=W/'FAThreeColorRepartition2039.py'
solversrc=oldsolver.read_text()
exec(solversrc[solversrc.index('def weights'):solversrc.index('# Original exact receiver')])
inp=W/'FA-SignedHallOnly-actual-plans.json'
data=json.loads(inp.read_text());assert len(data)==42
rows=[];failed=[];seen={};stats=collections.Counter()
for row in data:
 a,b,c,r,s,h=(row[k] for k in ('a','b','c','r','s','h'))
 M,d,E,K,N,Z,X,sg=(row[k] for k in ('M','d','ell','K','N','Z','X','sg'))
 assert any(z<0 for z in X) and all(z>=0 for z in Z) and all(Z[i]==X[i]+sg[i] and X[i]==K[i]*E[i]-N[i] for i in range(a))
 assert sum(Z)==sum(M[i]*d[i] for i in range(a)) and sum(sg)==row['sig']
 def dest(i,j):return (i+s+j)%a
 slack=list(row['paid']);new=[];bad=[]
 for i,G in enumerate(row['groups']):
  G=tuple((p,k,q,tuple(col)) for p,k,q,col in G)
  if all(len(set(g[3]))<=2 for g in G):new.append(G);continue
  assert h==3
  ell=tuple(E[dest(i,j)] for j in range(3));dd=d[i];m=M[i]
  subs=[group_two(dd,g,ell) for g in G];oldCap=reserved(dd,G);t=total(dd,G)
  out=tuple(g for xs in subs for g in xs) if all(x is not None for x in subs) else solve(dd,m,*t,ell,oldCap)
  if out is None:out=solve(dd,m,*t,ell,tuple(min(m,oldCap[j]+slack[dest(i,j)]) for j in range(3)))
  if out is None:bad.append(i);new.append(G);continue
  assert sum(g[0] for g in out)==m and total(dd,out)==t
  cap=reserved(dd,out)
  for j in range(3):slack[dest(i,j)]+=oldCap[j]-cap[j];assert slack[dest(i,j)]>=0
  new.append(out)
 if bad:
  failed.append(dict(key=[a,b,c,r,s,h],owners=bad));continue
 res=[0]*a;sent=[0]*a;idx=[]
 for i,G in enumerate(new):
  dd=d[i];assert sum(g[0] for g in G)==M[i] and total(dd,G)==total(dd,row['groups'][i])
  for gg in G:
   n,k,q,col=gg;assert len(set(col))<=2 and all(x<h for x in col)
   ar=amounts(dd,gg)
   slots=[]
   for j in range(k):
    x=[0,0,0]
    for v in range(min(j,dd)):x[col[v]]+=1
    if j<dd:x[col[j]]+=dd-j
    slots.append(x)
   for j in range(q):
    x=[0,0,0]
    for v in range(j):x[col[dd+v]]+=1
    x[col[dd+j]]+=dd-j;slots.append(x)
   assert len(slots)==n and all(sum(x)==dd and min(x)>=0 for x in slots) and ar==tuple(sum(x[j] for x in slots) for j in range(3))
   for j,v in enumerate(ar):
    if v:
     g=dest(i,j);assert g not in(i,(i+1)%a) and n<=E[g] and dd<=row['maxArm'][g]
     res[g]+=n;sent[g]+=v
  key=(dd,M[i],tuple(binary_group(dd,g) for g in G));seen.setdefault(key,len(seen));idx.append(seen[key])
 assert sent==Z
 for g in range(a):
  assert M[g]+M[(g-1)%a]<=c and K[g]<=min(M) and N[g]==r-M[g]-M[(g-1)%a]
  assert K[g]*E[g]-res[g]-sent[g]-(E[g]-1)*row['maxArm'][g]==slack[g]>=0
  assert N[g]+sent[g]-K[g]*E[g]==row['enough'][g]>=0
 rows.append(dict(a=a,b=b,c=c,r=r,s=s,plans=idx,maxArm=row['maxArm'],paidSlack=slack,enoughSlack=row['enough'],h=h))
 stats['h'+str(h)]+=1
plans=[None]*len(seen)
for k,i in seen.items():plans[i]=k
summary=dict(status='EXACT SIGNED arithmetic only, no actual rank or FA guard claim',total=len(data),twoColor=len(rows),remaining=len(failed),distinctPlans=len(plans),**stats,inputs={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (inp,oldsolver)})
for n,v in [('owners',rows),('unique-plans',plans),('fails',failed),('summary',summary)]:
 (W/f'FA-SignedHallTwoColor-{n}.json').write_text(json.dumps(v,separators=(',',':'))+'\n')
print(json.dumps(summary,indent=2))
