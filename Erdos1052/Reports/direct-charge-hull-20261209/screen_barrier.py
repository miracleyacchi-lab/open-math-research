from math import lcm,gcd
from functools import lru_cache
P=(3,5,7,11,13)
M=lcm(*P,*(p-1 for p in P))
@lru_cache(None)
def opts(t,rs):
    if any(x==0 for x in rs):return ()
    v=1<<(8-t); out={v}
    for j in range(t+1,9,2):
        for z in opts(j,tuple((pow(2,j-t,p)*x-1)%p for p,x in zip(P,rs))):out.add(v+z)
    return tuple(out)
maxv=0;bad=[];eligible=0
for m in range(0,M,2):
    if gcd(m+1,3*5*7*11*13)>1:continue
    # mandatory leaf 1; not assume first parent
    vals=[]
    for t in (1,3,5,7):
        v=opts(t,tuple((pow(2,m+t,p)-1)%p for p in P)) if gcd(m+t,3*5*7*11*13)==1 else ()
        vals.append(v if t==1 else (0,)+v)
    if not vals[0]:continue
    eligible+=1
    sums={0}
    for v in vals:sums={a+b for a in sums for b in v if a+b<256}
    if not sums:continue
    z=max(sums);maxv=max(maxv,z)
    if z>=251:bad.append((m,z))
print(M,eligible,maxv,len(bad),bad[:30])
