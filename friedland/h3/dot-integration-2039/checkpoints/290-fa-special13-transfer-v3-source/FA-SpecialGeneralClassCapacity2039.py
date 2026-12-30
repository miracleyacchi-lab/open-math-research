#!/usr/bin/env python3
"""Arithmetic potential only for arbitrary-d deleted-pair velocity
class groups. Each group size p and class sizes m_j with p-m_j>=d,
extra W=p*(p-d)-sum m_j^2, full singleton count dp+W. Necessary
baseline slack W<=max(0,-X_f) at next owner f. Per-group recipient
fit p<=ell_g and max eval weight 1+p-min(m_j)<=K_g. A source may
partition original owner marks into special groups and one remaining
ordinary group (or unused singleton marks, debit lost d per mark).
Maximum extra capacity alone is NOT a full feasible simultaneous
receiver plan or rank, and only these prior13 method rows are inspected.
"""
from pathlib import Path
import functools,json,hashlib
W=Path(__file__).resolve().parent
P=W/'FA-S2-CyclicProfileNecessary-13.json'
rows=json.loads(P.read_text())['rows']
@functools.lru_cache(None)
def parts(n,lo=1):
 if n==0:return ((),)
 return tuple((j,)+r for j in range(lo,n+1) for r in parts(n-j,j))
out=[]
for row in rows:
 a,b,c,r=row['key'];M=[(i+1)*r//a-i*r//a for i in range(a)];K=[b-m for m in M]
 E=[c-M[g]-M[g-1] for g in range(a)];N=[r-M[g]-M[g-1] for g in range(a)]
 X=[K[g]*E[g]-N[g] for g in range(a)];opts=[];total=0
 for i,m in enumerate(M):
  f=(i+1)%a;d=M[i]+M[f]-b;neg=max(0,-X[f])
  if not neg:continue
  candidates=[]
  for p in range(max(2,d+1),m+1):
   for cls in parts(p):
    if len(cls)<=1 or p-max(cls)<d:continue
    gain=p*(p-d)-sum(x*x for x in cls)
    if not 0<gain<=neg:continue
    gset=[g for g in range(a) if g not in(i,f) and p<=E[g] and 1+p-min(cls)<=K[g]]
    if gset:candidates.append((p,gain,cls,tuple(gset)))
  dp={(0,0):()}
  for use in range(m+1):
   for (p,w),Gs in list(dp.items()):
    if p!=use:continue
    for g in candidates:
     pp=p+g[0];ww=w+g[1]
     if pp<=m and ww<=neg:dp.setdefault((pp,ww),Gs+(g,))
  def effective(p,w):
   rem=m-p
   return w-(d*rem if 0<rem<d+1 else 0)
  best,groups=max(dp.items(),key=lambda z:(effective(*z[0]),-z[0][0]))
  net=max(0,effective(*best));total+=net
  if net:opts.append(dict(owner=i,f=f,d=d,M=m,negative=neg,net=net,groups=groups))
 deficit=sum(max(0,-x) for x in X)-row['sig']
 out.append(dict(key=row['key'],need=deficit,eligibleNetExtra=total,passesNecessary=total>=deficit,plans=opts))
print(*(f"{x['key']} need={x['need']} eligible={x['eligibleNetExtra']} necessary={x['passesNecessary']}" for x in out),sep='\n')
(W/'FA-SpecialGeneralClassCapacity-13.json').write_text(json.dumps(dict(status='arithmetic potential only; no joint receiver plan, rank, or membership',inputSHA=hashlib.sha256(P.read_bytes()).hexdigest(),rows=out),separators=(',',':'))+'\n')
