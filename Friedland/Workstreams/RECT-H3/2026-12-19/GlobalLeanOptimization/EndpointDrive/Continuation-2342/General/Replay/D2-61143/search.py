import random, itertools
def make(r,a,b,c,pts):
 cols=[]
 for x,y,z in pts:
  yz=sum(y>>j%100&1 and z << (j*c) or 0 for j in range(b))
  xz=sum(x>>i&1 and z << (i*b*c) or 0 for i in range(a))
  xy=sum((x>>i&1)*(y>>j&1) << ((i*b+j)*c) for i in range(a) for j in range(b))
  cols += [yz << (i*b*c) for i in range(a)] + [xz << (j*c) for j in range(b)] + [xy << k for k in range(c)]
 return cols
def pivots(c):
 basis={}
 for n,v in enumerate(c):
  w=1<<n
  while v:
   i=v.bit_length()-1
   if i not in basis:
    basis[i]=(v,w)
    break
   t,u=basis[i]
   v^=t;w^=u
 return basis
def search(a,b,c):
 r=(a*b*c+a+b+c-3)//(a+b+c-2)
 random.seed(30945+a+b+c)
 best=0
 for ti in range(50000):
  pts=[(random.randrange(1,1<<a),random.randrange(1,1<<b),random.randrange(1,1<<c)) for _ in range(r)]
  if len(set(x for x,y,z in pts))!=r or len(set(y for x,y,z in pts))!=r or len(set(z for x,y,z in pts))!=r: continue
  basis=pivots(make(r,a,b,c,pts))
  if len(basis)>best:
   best=len(basis)
   print(a,b,c,r,ti,best,pts if best==a*b*c else '',flush=True)
   if best==a*b*c:return pts
if __name__=="__main__":
 for c in (5,6,7,8):search(4,4,c)

