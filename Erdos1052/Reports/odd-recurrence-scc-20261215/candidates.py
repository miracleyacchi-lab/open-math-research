from math import isqrt, prod
import sys
M=int(sys.argv[1]) if len(sys.argv)>1 else 10000
# Intrinsic complete-tree test, followed by required parent constraints.
# Use only established edges; further restrictions would only remove candidates.
def prime(p):return p>=2 and all(p%q for q in range(2,isqrt(p)+1))
def factors(n):
    out=[]
    for p in range(2,isqrt(n)+1):
        while n%p==0:out.append(p);n//=p
    if n>1:out.append(n)
    return out
cl={}
for p in range(7,M+1):
    if p%3!=1 or not prime(p) or p in (79,157,313):continue
    ch=[q for q in factors(p+1) if q not in (2,5)]
    if any(q not in cl for q in ch):continue
    C={p}
    for q in ch:
        if C&cl[q]:break
        C|=cl[q]
    else:cl[p]=C
edges=[(103,13),(13,7),(73,37),(37,19),(61,31),(397,199)]
allowed={p:C for p,C in cl.items() if all(q not in C or r in C for r,q in edges)}
B=[(1,set())]
for p,C in allowed.items():
    B += [(x*p,S|C) for x,S in B if x*p<=M and not S&C]
assert len({x for x,S in B})==len(B)
print(*sorted(x for x,S in B),sep='\n')
print("candidate ordinary roots:",list(allowed),file=sys.stderr)
print("candidate products:",len(B),file=sys.stderr)
