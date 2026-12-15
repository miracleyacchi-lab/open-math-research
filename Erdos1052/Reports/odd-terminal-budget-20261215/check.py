from fractions import Fraction as F
from functools import lru_cache
from math import prod
from collections import deque

# Complete abstract root-token group. Each token has (parity, mod5, charge, branches).
tokens=[(0,1,0,0),(0,2,2,0),(0,2,0,1),(0,3,1,0),
        (0,3,0,1),(0,4,2,0),(1,4,1,0)]
# Costs >3 are not needed for minima; full residue group, charge 0..3, branches 0..2.
reachable={(0,1,0,0)}
todo=deque(reachable)
while todo:
    e,r,c,b=todo.popleft()
    for f,s,w,k in tokens:
        z=(e^f,r*s%5,c+w,b+k)
        if z[2]<=3 and z[3]<=2 and z not in reachable:
            reachable.add(z);todo.append(z)
tab=[[(0,0,0),(2,0,0),(1,0,0),(2,1,0)],
     [(3,2,1),(2,1,1),(3,1,1),(1,1,1)]]
for e in range(2):
    for r in range(1,5):
        for b in range(3):
            got=min(c for ee,rr,c,bb in reachable if ee==e and rr==r and bb<=b)
            assert got==tab[e][r-1][b]
    print("minimum certified charge, parity",e,":",tab[e])
m1=[[0,1,1,2],[3,2,2,1]]
m2=[[0,2,1,2],[3,2,3,1]]
for e in range(2):
    for r in range(1,5):
        assert min(c+b for b,c in enumerate(tab[e][r-1]))==m1[e][r-1]
        assert min(c+2*b for b,c in enumerate(tab[e][r-1]))==m2[e][r-1]

# Local residue implications in the proof, not primality assumptions.
for p in range(1,80,2):
    if p%8==1 and p%5 in (2,3):
        q=(p+1)//2
        assert q%4==1 and q%2==1
        if p%5==2: assert q%5==4
        if p%5==3:
            assert q%5==2 and ((q+1)//2)%5==4

def fac(n):
    out={}
    for p in range(2,n+1):
        if p*p>n:break
        while n%p==0:
            out[p]=out.get(p,0)+1;n//=p
    if n>1:out[n]=out.get(n,0)+1
    return out
def mu(n):
    f=fac(n)
    return 0 if any(k>1 for k in f.values()) else (-1)**len(f)
def chi(n):return 1 if n%4==1 else -1
for d in range(3,1000,2):
    f=fac(d);c=d//prod(f)
    E=-chi(c)*prod(chi(p)-1 for p in f)//2
    v=F(1)
    for u in range(1,d+1,2):
        if d%u==0:
            v*=F((1<<u)+1)**mu(d//u)
    assert v.denominator==1
    assert v.numerator%5==pow(3,E,5)
    assert v.numerator%8==(3 if all(k==1 for k in f.values()) else 1)
print("499 exact cyclotomic residue controls passed")

# Previous cap, now respecting the two-prime minimum index for positive Mobius type.
def rho(w,lam):
    z=F(5**w)/lam
    while z>=2:z/=2
    while z<1:z*=2
    return z
T=F(3072,3071);v=F(1280,1278);eta=F(1,4096)
D=61*67
for w in range(1,33):
    r=rho(w,F(3,2))
    assert r/2<1-eta
    assert r*(1-eta)>min(F(3,2),T*v**(w-1)*F(2*D+2,2*D+1))
print("scarce positive-Mobius lower charge 33 verified")
base=(25,33,20)
cost=((1,2,2),(4,2,5),(13,2,8),(16,5,14),(16,5,14))
assert sum(max(b-c for b,c in zip(base,row)) for row in cost)==149
@lru_cache(None)
def save(i,c):
    if i==5:return 0
    ans=save(i+1,c)
    for t,n in enumerate(c):
        if n:
            ct=list(c);ct[t]-=1
            ans=max(ans,base[t]-cost[i][t]+save(i+1,tuple(ct)))
    return ans
results=[]
for r in range(1,7):
    c=(0,2**(r-1)-1,2**(r-1))
    results.append(sum(x*y for x,y in zip(base,c))-save(0,c))
assert results==[2,9,59,242,666,1514]
print("squarefree rank 1..6:",results)

# Count squarefree escaping costs directly for finite supports (identity proved generally).
from itertools import combinations
from math import comb
for r in range(1,9):
    for r0 in range(r):
        for s in range(r+1):
            for s0 in range(max(0,s-(r-r0)),min(s,r0)+1):
                typ=[3]*s0+[1]*(r0-s0)+[3]*(s-s0)+[1]*(r-r0-s+s0)
                t1=t2=0
                for k in range(1,r+1):
                    for I in combinations(range(r),k):
                        if max(I)<r0:continue
                        rr=3 if k==1 and typ[I[0]]==3 else (4 if k==2 and all(typ[i]==3 for i in I) else 1)
                        t1+=m1[1][rr-1];t2+=m2[1][rr-1]
                N=(1<<r)-(1<<r0);A=comb(s,2)-comb(s0,2)
                assert (t1,t2)==(3*N-2*A-(s-s0),3*N-2*A)
print("squarefree escaping count identities passed")
print("all checks passed")
