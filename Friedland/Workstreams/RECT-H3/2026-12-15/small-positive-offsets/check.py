from random import Random
from collections import Counter
from even4 import route as r4
from odd1 import route as r1
rng=Random(2026121504)
for d,route in [(1,r1),(4,r4)]:
    cts=Counter();samples=[];example=None
    for j in range(1200):
        t=rng.randint(128,175);a=rng.randint(2*t+1,4*t+10);b=rng.randint(a,6*t+20);L=a+b-2
        E=t*(L-t+1)+d
        lo=max(b+1,a*b*L//(E+1)-L+1);hi=min((a-1)*(b-1)-1,a*b*L//E-L)
        if lo>hi:continue
        c=rng.randint(lo,hi)
        result=route(a,b,c,t,d)
        cts[result[0]]+=1
        if result[0]=='mixed':
            cts['nondivisible']+=int(result[1]>0)
            if len(samples)<6 and c*t<250000:samples.append((a,b,c,t,d))
            if example is None or c*t<example[2]*example[3]:example=(a,b,c,t,d)
    for v in samples:route(*v,full=True)
    print(d,dict(cts),'complete routings',len(samples),'example',example,flush=True)
    assert samples and cts['nondivisible']
