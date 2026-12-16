"""Exact GF2 tangent columns with first-order cluster corrections."""
import random,sys,json
from pathlib import Path
def kron(x,y,n):
 out=0
 while x:
  j=(x&-x).bit_length()-1;out|=y<<(n*j);x^=1<<j
 return out

def cols(a,b,c,pts):
 X,Y,Z,D=zip(*pts)
 for x,y,z,d in pts:
  yz=kron(y,z,c)
  for i in range(a):yield yz<<(i*b*c)
  xz=kron(x,z,b*c)
  for j in range(b):yield xz<<(j*c)
  xy=kron(x,y,b);w=kron(xy,1,c)
  for l in range(c):yield w<<l
 for t,(x,y,z,d) in enumerate(pts):
  for s,(xx,yy,zz,dd) in enumerate(pts):
   if x==xx and t!=s:
    yield kron(d^dd,kron(y,zz,c),b*c)
def solve(m,cols,make=False):
 poles=[0]*m;coeff=[0]*m;r=0
 for j,x in enumerate(cols):
  y=1<<j if make else 0
  while x:
   i=x.bit_length()-1
   if (p:=poles[i]):x^=p;y^=coeff[i]
   else:
    poles[i]=x;coeff[i]=y;r+=1;break
 if r<m or not make:return r
 for i,x in enumerate(poles):
  y=coeff[i]
  x ^= 1<<i
  while x:
   z=(x&-x).bit_length()-1;x ^= 1<<z;y^=coeff[z]
  coeff[i]=y
 return coeff
def randpts(rng,a,b,c,r):
 X=list(range(1,1<<a));rng.shuffle(X)
 V={x:rng.sample([d for d in range(1<<a) if d<d^x],8) for x in X}
 return [(x,rng.randint(1,(1<<b)-1),rng.randint(1,(1<<c)-1),V[x].pop()) for x in (X*8)[:r]]
def run(a,b,c,num):
 r=(a*b*c+a+b+c-3)//(a+b+c-2);m=a*b*c;rand=random.Random(b*101+c*599+1521)
 name=Path(f'Crossed{a}_{b}_{c}.json')
 if name.exists():
  assert solve(m,cols(a,b,c,json.loads(name.read_text())))==m
  print(name,'OK');return
 for j in range(num):
  pts=randpts(rand,a,b,c,r)
  rank=solve(m,cols(a,b,c,pts))
  print((a,b,c),r,'rank',rank,'missing',m-rank,'trial',j,flush=True)
  if rank==m:
   name.write_text(json.dumps(pts)+'\n')
   return
if __name__=='__main__':run(*map(int,sys.argv[1:]))
