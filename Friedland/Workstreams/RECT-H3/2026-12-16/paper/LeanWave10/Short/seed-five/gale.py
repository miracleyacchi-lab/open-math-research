from pathlib import Path
import math,random,json
from search import make,pivots
def basis(cols):
 B={}
 for v in cols:
  while v:
   i=v.bit_length()-1
   if i in B:v^=B[i]
   else:B[i]=v;break
 return B
def nk(B,n):
 for i in range(n):
  if i not in B:
   v=1<<i
   for j in sorted(B):v+=((B[j]&v).bit_count()%2)<<j
   yield v
def pairs(x,y,a,b):return sum(y<<(b*i) for i in range(a) if x>>i&1)
def find(a,b,c,seed=0):
 n=a*b
 r=(n*c+a+b+c-3)//(a+b+c-2)
 e=n-r
 g=r-c
 random.seed(n+c+seed)
 x=[*random.choices(range(1,1<<a),k=r)]
 y=[*random.choices(range(1,1<<b),k=r)]
 z=[random.randrange(1,1<<g) for _ in range(r)]
 def cost():
  P=[pairs(X,Y,a,b) for X,Y in zip(x,y)]
  B=basis(P)
  if len(B)<r:return 100
  irr=[i for i in range(n) if i not in B]
  hist=[]
  for X,Y,Z in zip(x,y,z):
   T=basis(P+[(Y<<(b*i)) for i in range(a)]+[pairs(X,1<<j,a,b) for j in range(b)])
   for w in nk(T,n):
    u=sum(((w>>p)&1)<<j for j,p in enumerate(irr))
    hist.append(sum(u<<(e*j) for j in range(g) if Z>>j&1))
  return len(hist)-len(basis(hist))
 d=cost()
 for t in range(3000):
  ii=random.randrange(r)
  case=random.choice((0,1,2,2))
  arr=(x,y,z)[case]
  prev=arr[ii]
  arr[ii]=random.randrange(1,1<<(a,b,g)[case])
  e2=cost()
  if e2==0:
   gz=[sum(((v>>k)&1)<<j for j,v in enumerate(z)) for k in range(g)]
   Z=list(nk(basis(gz),r))
   if len(Z)!=c:arr[ii]=prev;continue
   pts=list(zip(x,y,[sum(((v>>i)&1)<<j for j,v in enumerate(Z)) for i in range(r)]))
   assert len(pivots(make(r,a,b,c,pts)))==a*b*c
   Path(f'wit-{a}-{b}-{c}.json').write_text(json.dumps(pts))
   print(a,b,c,'found at',t,flush=True)
   return
  if e2<=d or random.random()<math.exp((d-e2)*3):
   d=e2
  else:arr[ii]=prev
 print(a,b,c,'failed')
