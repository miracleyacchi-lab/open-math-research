from itertools import product
from math import gcd, isqrt
from collections import Counter
C=Counter()
def runs(a):return sum(i==0 or a[i]!=a[i-1] for i in range(len(a)))
for k in range(13):
 for s in (1,2,3):
  for w in product((2,3),repeat=k):
   x=s
   for m in w:
    x=(m*x-1)%5
    if x not in (1,2,3):break
   else:
    assert runs(w)<=4;C['graph_words']+=1
for s in range(15):
 for w in product((4,10,16,2,8),repeat=6):
  x=s;v=[]
  for m in w:
   x=(m*x-1)%15
   if gcd(x,15)!=1:break
   v.append(x)
  else:
   assert all(x%3==1 for x in v[1:]) and all(m in (2,8) for m in w[2:])
   assert all(x%5 in (1,2,3) for x in v[2:]) and runs(w[3:])<=4;C['low_segments']+=1
for p in range(3,200,2):
 if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
 for m in range(2,102,2):
  if gcd(p,m)!=1:continue
  x=0
  for i in range(p):
   x=(m*x-1)%p
   if x==0:break
  assert x==0;C['affine_returns']+=1
for a,b,c,d,z in product(range(4),repeat=5):
 assert min(z+a+b+c+d-i-j for i in (a,b) for j in (c,d))==z+min(a,b)+min(c,d);C['dispersion']+=1
print(dict(sorted(C.items())))
