from random import Random
from collections import Counter
from even_reference import route
rng=Random(1415)
count=Counter();samples={}
for t in (14,15):
    for d in range(6,2*(t*t//16)+1,2):
        for _ in range(3000):
            a=rng.randint(2*t+1,5*t);b=rng.randint(a,8*t);L=a+b-2;E=t*(L-t+1)+d
            lo=max(b+1,a*b*L//(E+1)-L+1);hi=min((a-1)*(b-1)-1,a*b*L//E-L)
            if lo>hi:continue
            c=rng.randint(lo,hi)
            typ,q,B0=route(a,b,c,t,d)
            count[t]+=1
            if typ=='mixed':samples.setdefault((t,d,bool(q),bool(B0)),(a,b,c,t,d))
for s in samples.values():route(*s,full=True)
print("even extension arithmetic and rank conditions:",dict(count))
print("even extension complete allocations:",len(samples))
