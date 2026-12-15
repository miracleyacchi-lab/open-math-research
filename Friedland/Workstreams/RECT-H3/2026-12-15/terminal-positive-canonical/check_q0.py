from check import route
from collections import Counter
samples={};count=0
for t in range(21,34):
 for a in range(2*t+1,3*t):
  for b in range(max(a,t*t-4*t),t*t+3*t,3):
   L=a+b-2
   for u in (1,2):
    n=(t-1)*u
    for g in range((-(a*b+n))%t,4*t,t):
     if g<=0:continue
     c=(a*b+n+g)//t-L
     sig=c*g-n*L
     d=t*(t-1)-g
     if b<c<(a-1)*(b-1) and d<=L-2*t-1 and 0<=sig<L+c:
      R=t*c-n;assert R==(a*b*c+L+c-1)//(L+c)
      typ=route(a,b,c,t,g);count+=1
      D=(t-1)*(L-t)+d
      key=(u,d%2,D%2,(c-u)%2,sig==0)
      samples.setdefault(key,(a,b,c,t,g))
for x in samples.values():route(*x,full=True)
print('q=0 targeted arithmetic',count,'full routing',len(samples))
print('samples',samples)
