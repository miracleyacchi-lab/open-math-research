from collections import Counter
from functools import lru_cache
import check
check.subset=lru_cache(maxsize=None)(check.subset)
from check import plan, original, route_adjacent
from math import ceil
# G3/G4 theorem gates, parity, all arithmetic cases; actual star schedules sampled
cnt=Counter();g3_samples=Counter();g4_samples=0
for a in range(4,60):
 for b in range(a,140):
  L=a+b-2
  for t in range(3,(a+1)//2):
   E=t*(L-t+1);R=a*b-E
   lo=max(b+1,((R-1)*L)//(E+1)+1);hi=min((a-1)*(b-1)-1,R*L//E)
   for c in range(lo,hi+1):
    assert original(a,b,c)==(L,R,E)
    u0=t*c-R
    if u0<=0:continue
    u=(u0+t-2)//(t-1);v=c-u
    if u*L>t*c:continue
    D=E-L
    if D%2 and (u%2 or u<4):continue
    assert u*D<=v*t*(t-1)
    assert R>=L+1 and a-1>=2*t
    w=L-4*t;assert 2*w>=t-1
    if D%2:assert 2*w>=t
    for r in range(2,min(a-1,2*t-2)+1):
     penalty=ceil(L/t)*((2*t-r)**2//4)+(2 if D%2 and r==2 else 0)
     assert (a-1-r)*(b-1-r)>=penalty
    cnt['G3 integral' if u0%(t-1)==0 else 'G3 rounding relaxed']+=1
    key=(t,D%2,u0%(t-1)!=0)
    if g3_samples[key]<8:
     slots,moves,bridges=plan(t,L,u,v)
     g3_samples[key]+=1
     cnt['sampled moved']+=int(moves>0)
  for e in (-1,0):
   E=2*L+e;R=a*b-E
   lo=max(b+1,((R-1)*L)//(E+1)+1);hi=min((a-1)*(b-1)-1,R*L//E)
   for c in range(lo,hi+1):
    assert original(a,b,c)==(L,R,E)
    u=max(0,2*c-R);v=c-u
    assert u*(E-L)+v*(E-2*L+2)<=2*v
    assert a>=5 and R>=L+1
    if e==-1:
     q=(L-1)//2
     assert R-1+q>=2*(L-2) and R-2>=2*(L-4)
     assert v>=6
    else:
     assert u==0 and R-1>=2*(L-4)
    cnt['G4 '+str(e)]+=1
    if g4_samples<300:
     route_adjacent(a,b,c)
     g4_samples+=1
print('complete interval arithmetic',dict(cnt))
print('sampled constructive schedules G3',sum(g3_samples.values()),'G4',g4_samples)
