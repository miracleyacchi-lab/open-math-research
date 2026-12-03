import random,time,json
A,B,C,R=4,6,11,14
s=A+B+C
rng=random.Random(202612020103)
pow3=[3**i for i in range(C)]
def tern(word,n):
 return [(word//3**i)%3 for i in range(n)]
def plus(a1,a2,b1,b2):
 a0=~(a1|a2);b0=~(b1|b2)
 return (a1&b0)|(a0&b1)|(a2&b2), (a2&b0)|(a0&b2)|(a1&b1)
def rank(pts):
 xyz=[(tern(x,A),tern(y,B),tern(z,C)) for x,y,z in pts]
 piv={}
 for i in range(A):
  for j in range(B):
   for k in range(C):
    a=b=0
    for t,(x,y,z) in enumerate(xyz):
     base=t*s
     for col,v in ((base+i,y[j]*z[k]%3),(base+A+j,x[i]*z[k]%3),(base+A+B+k,x[i]*y[j]%3)):
      if v==1:a|=1<<col
      elif v==2:b|=1<<col
    while a|b:
     p=(a|b).bit_length()-1
     old=piv.get(p)
     if old is None:
      if (b>>p)&1:a,b=b,a
      piv[p]=(a,b);break
     if (a>>p)&1:a,b=plus(a,b,old[1],old[0])
     else:a,b=plus(a,b,old[0],old[1])
 return len(piv)
if __name__=='__main__':
 best=0;start=time.perf_counter()
 for attempt in range(1,501):
  pts=[(rng.randrange(1,3**A),rng.randrange(1,3**B),rng.randrange(1,3**C)) for _ in range(R)]
  r=rank(pts)
  if r>best:
   best=r;print('best',attempt,best,'elapsed',time.perf_counter()-start,flush=True)
  if r==A*B*C:
   with open('/mnt/data/friedland_4_6_11_GF3_witness.json','w') as f:json.dump({'dims':[A,B,C],'r':R,'field':3,'factors':pts,'rank':r},f)
   print('SUCCESS',attempt,round(time.perf_counter()-start,4),flush=True)
   break
 else:print('NO_SUCCESS',best,flush=True)
