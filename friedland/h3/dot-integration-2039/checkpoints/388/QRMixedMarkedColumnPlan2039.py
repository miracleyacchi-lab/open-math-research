"""New genuine marked-source leader factor with y=f_h - f_0.
Arithmetic allocation and explicit structural coefficient replay only.
NO rank generation. Mixing in exactly one nonfixed source column;
no ordinary pure marked-column labels, hence actual private bottom
marked cells give isolated owner0 group coordinates.
"""
import json,itertools,collections,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
R=[z for z in json.loads((D/'QRDistinctGroupRemaining2039.json').read_text()) if not z['p'][-1]]
prior={z['index'] for z in json.loads((D/'QRSharedTopMarkedTargetPlans2039.json').read_text())}
R=[z for z in R if z['index'] not in prior and z['p'][4]==1]
def ceil(a,b):return -(-a//b)
def comps(n,d):
 if d==1:yield (n,);return
 for v in range(n+1):
  for w in comps(n-v,d-1):yield (v,)+w
def col(a,k,d,m,G,t,allow):
 if d==0:return []
 q=max(1,ceil(G,m));q0=1 if m==1 else max(1,ceil(G+1-a,m-1))
 for us in comps(k-1,d):
  if sum(x==0 for x in us)>1:continue
  if t and us[0]<1:continue # target owner1 in special group
  for z in range(d): # owner0 unique support group
   if us[z]<1+int(t and z==0):continue
   bs=[];mixed=[]
   for j,sz in enumerate(us):
    th=q0 if t and j==0 else q
    b=max(0,th-1-sz);flag=False
    if allow and j!=z and b>=2:
     b-=1;flag=True # actual extra owner0, retain a bottom private sentinel
    bs.append(b);mixed.append(flag)
   if sum(bs)<=a-k:
    bs[0]+=a-k-sum(bs)
    return us,z,bs,mixed
def plan(p):
 a,k,n,H,s,m,G,t,same=p
 assert s and not same
 if H<a-1:return
 target=k*(n-1)-(H-(a-1))
 if not 0<=target<=k*(n-1):return
 for mixcol in range(n-1):
  A=[[col(a,k,d,m,G,t,j==mixcol) for d in range(k+1)] for j in range(n-1)]
  for ds in itertools.product(range(k+1),repeat=n-1):
   if sum(ds)!=target:continue
   if all(A[j][d] is not None for j,d in enumerate(ds)):
    xx=[A[j][d] for j,d in enumerate(ds)]
    if any(v and any(v[3]) for v in xx):return mixcol+1,xx
out=[];cellcounts=collections.Counter()
for z in R:
 p=z['p'];a,k,n,H,s,m,G,t,same=p
 v=plan(p)
 if not v:continue
 mixcol,cols=v
 shared=2 if t else 1 # NEVER owner0 or actual marked receiver owner1
 assert shared<k
 groups=[];assign={}
 for j,w in enumerate(cols,1):
  if not w:continue
  us,z0,bs,mixed=w
  ng=len(us);tops=[set() for _ in range(ng)]
  tops[z0].add(0)
  if t:tops[0].add(1)
  remaining=[i for i in range(k) if i not in {shared,0}|({1} if t else set())]
  off=0;bot=k
  for g,sz in enumerate(us):
   take=sz-len(tops[g]);assert take>=0
   tops[g].update(remaining[off:off+take]);off+=take
   bottom=list(range(bot,bot+bs[g]));bot+=bs[g]
   if mixed[g]:assert j==mixcol and 0 not in tops[g] and bottom
   rowset=set(bottom)|tops[g]|{shared}|({0} if mixed[g] else set())
   good={(i,v0) for i in rowset for v0 in range(m)}
   if t and 1 in tops[g]:good|={(i,0) for i in range(a)}
   idx=len(groups)
   for i in bottom:
    assert (i,j) not in assign;assign[i,j]=idx
   groups.append({"col":j,"bottom":bottom,"topUnique":sorted(tops[g]),
     "shared":shared,"mixed":mixed[g],"good":sorted(good)})
  assert off==len(remaining) and bot==a
 assert len(groups)+(a-k)*(n-1)==a*n-H-1
 # Actual J-projected private top/marked-bottom coefficient = +1.
 private={}
 for i in range(k):
  for j in range(1,n):
   owners=[g for g,h in enumerate(groups) if h["col"]==j and i in set(h["topUnique"])|{h["shared"]}]
   if len(owners)==1:private[(i,j,i)]=owners[0]
 for i in range(k,a):
  owners=[g for g,h in enumerate(groups) if h["mixed"] and i in h["bottom"]]
  assert len(owners)<=1 # all mixing in exactly one actual column
  if owners:private[(i,0,0)]=owners[0]
 for g,h in enumerate(groups):
  pr={owner for (i,j,owner),v in private.items() if v==g}
  ar=set(h["bottom"]);sup=set(h["topUnique"])|{h["shared"]}
  for i,j in h["good"]:
   if i in ar:kind="assigned"
   elif i in pr:kind="private"
   elif i in sup and sup-{i}<=pr:kind="leaderLast"
   elif t and j==0 and any(owner==1 and v==g for (_,_,owner),v in private.items()):kind="targetPrivate"
   else:raise AssertionError((p,g,i,j))
   cellcounts[kind]+=1
  assert a*m-len(set(map(tuple,h["good"]))|({(1,0)} if t else set()))<=a*m-G-t
 out.append({"index":z["index"],"p":p,"mixedCol":mixcol,"groups":groups,"sourceMarkedColumnOrdinary":0})
assert len(out)==13
p=D/'QRMixedMarkedColumnPlan2039.json';p.write_text(json.dumps(out,separators=(',',':'))+'\n')
print("new",len(out),"groups",sum(len(z["groups"]) for z in out),"good",sum(cellcounts.values()),dict(cellcounts))
print("data_sha",hashlib.sha256(p.read_bytes()).hexdigest())
