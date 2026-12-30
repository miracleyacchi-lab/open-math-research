#!/usr/bin/env python3
"""Independent integer-only replay of stored generalized special candidate
(no scipy/MILP, no rank, no same search). Recompute all actual directed-edge
singleton weights, original ordinary per-weight incidence, literal physical
owner group partition, source baseline deficit, and all receiver seat maps.
"""
from pathlib import Path
import json,collections,hashlib
W=Path(__file__).resolve().parent;P=W/'FA-SpecialOrderedClassColors12-positive.json'
if not P.exists():raise SystemExit('SOURCE ONLY: no authorized new solver output')
A=json.loads(P.read_text());assert len(A)<=12
old={tuple(x['key']) for x in json.loads((W/'FA-SpecialGeneralClassPlan13-positive.json').read_text())}
keys=[tuple(x['key']) for x in A];assert len(set(keys))==len(keys) and not set(keys)&old
out=[]
for x in A:
 a,b,c,r=x['key'];M=x['M'];d=x['d'];K=x['K'];ell=x['ell'];N=x['N'];X=x['X'];G=x['groups']
 assert len(M)==a and sum(M)==r
 assert K==[b-m for m in M] and min(M)>=max(K)
 assert d==[M[i]+M[(i+1)%a]-b for i in range(a)]
 assert ell==[c-M[i]-M[i-1] for i in range(a)] and N==[r-M[i]-M[i-1] for i in range(a)]
 assert X==[K[i]*ell[i]-N[i] for i in range(a)]
 assert [sum(g['p'] for g in G if g['owner']==i) for i in range(a)]==M
 deficit=[0]*a;recv=[{} for _ in range(a)];lost=0
 for t,g in enumerate(G):
  i,p,dd=g['owner'],g['p'],g['d'];f=(i+1)%a;assert dd==d[i] and p>=1
  if g['kind']=='unused':
   lost+=dd*p;continue
  if g['kind']=='special':
   cls=[j for j,n in enumerate(g['classes']) for _ in range(n)]
   assert len(cls)==p and len(set(cls))>=2
   colors=g['classColors'];assert len(colors)==len(g['classes']) and all(0<=v<a and v not in(i,f) for v in colors)
   # Independent directed-pair enumeration, not reuse solver slot formula.
   ar=[sum(j!=k for k in cls) for j in cls]
   assert min(ar)>=dd and sum(ar)-dd*p==g['W']
   deficit[f]+=sum(ar)-dd*p
   subtotal=0
   for dest in set(colors):
    arm=[sum(k!=j and colors[min(j,k)]==dest for k in cls) for j in cls]
    if any(arm):recv[dest][t]=[z+1 for z in arm];subtotal+=sum(arm)
   assert subtotal==sum(ar)
  elif g['kind']=='ordinary':
   k,q,colors=g['k'],g['q'],g['color'];assert k+q==p and k>=dd+1 and 0<=q<=dd and len(colors)==dd+q
   assert all(j not in(i,f) and 0<=j<a for j in colors)
   for dest in set(colors):
    ar=[]
    for u in range(k):
     # Actual main: skip eval and choose first d other main positions;
     # recipient min(source,eval) of literal pair.
     sel=[j for j in range(k) if j!=u][:dd]
     assert len(sel)==dd and min([min(j,u) for j in sel],default=0)>=0
     ar.append(sum(colors[min(j,u)]==dest for j in sel))
    for u in range(q):
     # Earlier tail singleton j<u, remaining d-u combinations at own tail.
     ar.append(sum(colors[dd+j]==dest for j in range(u))+(dd-u)*(colors[dd+u]==dest))
    assert any(ar) and len(ar)==p
    recv[dest][t]=[z+1 for z in ar]
  else:raise AssertionError('unknown group')
 assert deficit==x['extra'] and lost==x['lost']
 assert all(v<=max(0,-X[g]) for g,v in enumerate(deficit))
 assert sorted(s['g'] for s in x['seats'])==list(range(a))
 for s in x['seats']:
  g=s['g'];maps={int(t):v for t,v in s['assignment'].items()};assert set(maps)==set(recv[g])
  load=[0]*ell[g];sent=reserved=0
  for t,w in recv[g].items():
   q=maps[t];assert len(q)==len(w)<=ell[g] and len(set(q))==len(q)
   assert all(0<=j<ell[g] for j in q)
   for j,v in zip(q,w):load[j]+=v
   sent+=sum(w)-len(w);reserved+=len(w)
  assert load==s['load'] and all(v<=K[g] for v in load)
  assert sent==s['sent'] and reserved==s['reserved'] and sent>=max(0,X[g])
  empty=K[g]*ell[g]-sum(load)
  assert 0<=empty<=N[g]-reserved and empty==s['empty']
 total=sum(s['sent'] for s in x['seats'])
 assert total==sum(M[i]*d[i] for i in range(a))+sum(deficit)-lost
 out.append(dict(key=x['key'],sourceExtra=sum(deficit),unusedLost=lost,actualTransferred=total,groups=len(G),seats=sum(ell),minSlack=min(K[s['g']]-max(s['load'],default=0) for s in x['seats']),minEnough=min(N[s['g']]+s['sent']-K[s['g']]*ell[s['g']] for s in x['seats'])))
print(json.dumps(dict(status='Integer replay PASS only, no rank/FA membership',inputSHA=hashlib.sha256(P.read_bytes()).hexdigest(),rows=out),indent=2))
