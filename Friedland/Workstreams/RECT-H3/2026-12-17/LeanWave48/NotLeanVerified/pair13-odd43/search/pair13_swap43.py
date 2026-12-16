"""Fixed-axis entrance only. Small exact common-basis repair after rank basis.
One swap is scored by 3x3 minors in an actual three-dimensional nullspace.
"""
from pair13_search43 import *
from pathlib import Path
from time import monotonic
P=65537

def allcolumns(d):
 a,q,_,H,E,K,D,c1,c2,X,V,Z,must,opts=(d[i] for i in ('a','q','n','H','E','K','D','c1','c2','X','V','Z','must','opts'))
 def val(i,h,k):return Z[i][k]*V[i][(h+k)%q]
 C={(i,b):[(64//val(i,b-i,k))*val(1-i,b-i,k) for k in K] for i in (0,1) for b in (0,1)}
 extra=[(u,v) for s in [H,q-5] for u,v in [(s,s),(s,s-1),(s+1,s)]]
 def col(e,k):
  g=[X[i][E.index(e)]*val(i,e,k) for i in (0,1)]
  def row(i,b,h):return g[i]*int((h-k)%q<e+i and (h!=k or b))
  def vertical(c,u):
   if u in E:return int(e==u and k==c)
   if u==1:return row(0,1,c)
   if u==q-1:return row(1,0,c)
   if u==0:return row(1,1,c) if c==c1 else row(0,0,c)
   raise ArithmeticError((c,u))
  def response(h,b):
   if h in K:
    if h==(c1,c2)[b]:return vertical(h,0)
    return row(b,b,h)
   return vertical((c2,c1)[b],h)
  Y=[]
  for i in (0,1):
   Y.extend(g[i]*int(e==v) for v in E)
   Y.extend(row(i,1,h) for h in D)
   Y.extend(sum(v*row(i,b,h) for v,h in zip(C[i,b],K)) for b in (0,1))
  Y.extend([row(0,0,c1),row(1,1,c2)])
  assert len(Y)==46
  for h in range(q):Y.extend([response(h,0),response((h-2)%q,1)])
  for u,v in extra:Y.extend([response(u,0),response(v,1)])
  return Y
 return {s:col(*s) for s in must+opts}

def echelon(C,order,m=46):
 ny=len(next(iter(C.values())))
 V={};pivs=[];other=[];must=set(order[:18])
 for s in order:
  v=C[s]+[0]*m
  if len(pivs)<m:v[ny+len(pivs)]=1
  for d,w in V.items():
   u=v[d]
   if u:v=[(x-u*y)%P for x,y in zip(v,w)]
  r=next((j for j in range(m) if v[j]),None)
  if r is None:
   if s in must:return None
   if len(pivs)<m:v[ny+len(pivs)]=0
   other.append((s,v[m:ny],v[ny:]));continue
  z=pow(v[r],-1,P);V[r]=[x*z%P for x in v];pivs.append(s)
 return (pivs,other) if len(pivs)==m else None

def misses(f,g):
 return sum((a*d-b*c)%P==0 for a,b,c,d in zip(f[::2],f[1::2],g[::2],g[1::2]))

def fix(d,until):
 C=allcolumns(d); E=echelon(C,list(C))
 if E is None:return
 B,other=E
 best=len(next(iter(C.values())));pair=None
 # All possible one-swap successors from an initial best pair of free columns.
 for v,w in combinations(other,2):
  m=misses(v[1],w[1])
  if m<best:
   pair=(v,w);best=m
   if m==0:return B+[v[0],w[0]]
 if pair is None:return
 for _ in range(8):
  if monotonic()>=until:return
  v,w=pair;F=B+[v[0],w[0]]; chosen=None
  for f,Q,Z in other:
   if f in (v[0],w[0]):continue
   cross=[]
   for i in range(0,len(Q),2):
    a,b,c,d1,e,f1=v[1][i],v[1][i+1],w[1][i],w[1][i+1],Q[i],Q[i+1]
    cross.append(((c*f1-d1*e)%P,(e*b-f1*a)%P,(a*d1-b*c)%P))
   if sum(x==y==z==0 for x,y,z in cross)>=best: continue
   for j in range(18,46):
    a,b,c=v[2][j],w[2][j],Z[j]
    if not (a or b or c):continue
    m=sum((a*x+b*y+c*z)%P==0 for x,y,z in cross)
    if m<best:
     chosen=[s for k,s in enumerate(F) if k!=j]+[f];best=m
     if m==0:return chosen
   if monotonic()>=until:return
  if chosen is None:return
  marks=set(chosen)
  tmp=echelon(C,chosen+[s for s in C if s not in marks]);assert tmp is not None
  B,other=tmp;pair=tuple(v for v in other if v[0] in marks);assert len(pair)==2
  assert best==misses(pair[0][1],pair[1][1])

def main():
 rng=Random(3287419);t=monotonic();until=t+5;n=0
 while monotonic()<until:
  q=rng.choice((29,31,33,35,37,39,41,43,45,47,51,55,61))
  l=rng.randrange(5,min(q-22,17));E=sorted(rng.sample(range(l+4,q-9),9))
  d=data(q,l,E,rng.randrange(1000000));n+=1
  if not d:continue
  F=fix(d,until)
  if F:
   d['free']=F;d.pop('must');d.pop('opts')
   Path('pair13seed43.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
   print('candidate',q,l,E,n,flush=True);return
 print('no candidate',n)
if __name__=='__main__':main()
