#!/usr/bin/env python3
from math import isqrt

def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))

def tree(C):
    H=4*C
    stack=[(p,d) for p in range(3,4*C+2,2) if prime(p) for d in range(1,H+1)]
    seen=set(); edges=0
    while stack:
        p,d=stack.pop()
        if (p,d) in seen: continue
        seen.add((p,d))
        for m in range(2,5*C+1):
            q,e=m*p-1,m*d-C
            if 1<=e<=H and prime(q):
                stack.append((q,e));edges+=1
    return len(seen),edges,max([4*C+1]+[p for p,d in seen])

rows={C:tree(C) for C in range(1,7)}
for C,v in rows.items(): print(C,*v)
assert list(rows.values())==[(10,4,19),(40,20,73),(91,46,601),(148,75,1009),(253,147,21661),(330,182,6397)]
ps=[p for p in range(3,201,2) if prime(p)]
stack=[(p,p+1) for p in ps]; checked=0; chains=0
while stack:
    p,N=stack.pop();chains+=1
    for A in range(2,7):
        Y=rows[A][2];D=2*A*(4*A*Y+1)
        for B in range(1,A):
            d=A*p-B*N
            if d>0:
                assert d*D>=A*p
                checked+=1
    for q in ps:
        if q>p and (q+1)%p==0:
            stack.append((q,N*((q+1)//p)))
print('finite rays',chains,'gap checks',checked)
