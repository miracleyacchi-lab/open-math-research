from verify import base
from math import gcd
import sys
ratios=[(3,2),(4,3),(5,3),(5,2),(6,5),(7,4),(7,3)]
for m,k in ratios:
 l=m+k;cnt=0
 for p in (1009,1013):
  for z in range(m):
   for a in range(z//2+1):
    b=z-a;u=l+a;v=l+b;d=k*(u+v-2)//m
    _,_,rr=base(u,v,m,k,d,p)
    assert rr==m*d,(m,k,u,v,d,p,rr)
    cnt+=1
  print('PASS_PRIME',m,k,p,cnt,flush=True)
 print('PASS_RATIO',m,k,cnt,flush=True)
