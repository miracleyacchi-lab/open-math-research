"""Exact finite prefix certificates and rational comparisons. No exponent cutoff."""
from math import isqrt, prod
from fractions import Fraction as F
from functools import lru_cache

def U(p): return F(p+1,p-1)
def f(p): return F(p+1,p)
B=10**6
spf=list(range(B+2))
for i in range(2,isqrt(B+1)+1):
    if spf[i]==i:
        for j in range(i*i,B+2,i):spf[j]=min(spf[j],i)

def factors_spf(n):
    out=[]
    while n>1:
        q=spf[n];k=0
        while n%q==0:n//=q;k+=1
        out.append((q,k))
    return out

small=[p for p in range(2,isqrt(B+1)+1) if spf[p]==p]
def factors_trial(n):
    out=[]
    for q in small:
        if q*q>n:break
        if n%q:continue
        k=0
        while n%q==0:n//=q;k+=1
        out.append((q,k))
    if n>1:out.append((n,1))
    return out

def closure(factor):
    g={}
    for p in range(3,B+1,2):
        if spf[p]!=p or p in (3,5,7):continue
        ch=[];w=0
        for q,k in factor(p+1):
            if q==2:continue
            if q==5:w+=k;continue
            if k!=1 or q not in g:break
            ch.append(q)
        else:
            t={p}
            for q in ch:
                if t&g[q][1]:break
                t|=g[q][1];w+=g[q][2]
            else:
                if w<=1:g[p]=(tuple(ch),frozenset(t),w)
    return g
g=closure(factors_spf)
assert g==closure(factors_trial)
assert len(g)==155
def best(sub):
    parents={p:[] for p in sub}
    for p,(ch,t,w) in sub.items():
        for q in ch:
            if q in parents:parents[q].append(p)
    ret={}
    for p in sorted(sub,reverse=True):
        ret[p]=f(p)*max([F(1)]+[ret[q] for q in parents[p]])
    return ret

pure={p:t for p,t in g.items() if t[2]==0}
paid={p:t for p,t in g.items() if 19 in t[1]}
assert len(pure)==29 and len(paid)==51
bp=best(pure);bc=best(paid)
L=[p for p in pure if not pure[p][0]]
assert L==[31,127,8191,131071,524287]
K=prod(bp[p]*F(B+2,B) for p in L)/(1-F(4,B-1))
V=bc[19]*F(B+2,B)
T=F(3072,3071)
crude=U(31)*U(127)*T
C=F(581,500)
assert max(K*V,K*U(79),crude)<C
print("Independent factorization closures:",len(g),len(pure),len(paid))
print("exact one-charge bound:",C,"detailed",float(K*V))
# Small-index exclusion, only q<=59 needed.
def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
paths={7:[43,11,3],13:[2731,683,3],19:[174763,43691,3],
       31:[715827883,59,3],37:[25781083,920753,3],
       43:[2932031007403,83,3]}
assert [q for q in range(7,60) if prime(q) and q%3==1]==list(paths)
for q,ps in paths.items():
    assert all(prime(p) for p in ps)
    assert pow(2,q,ps[0])==ps[0]-1
    assert all((p+1)%s==0 for p,s in zip(ps,ps[1:]))
print("q<=59 compatible odd index primes excluded:",list(paths))

eta=F(1,4096); t=1-eta; R=F(124,123)
def rho(w,lam):
    x=F(5**w)/lam
    while x>=2:x/=2
    while x<1:x*=2
    return x

for w in range(1,31):
    for lam in (F(1),F(3,2),F(2,3)):
        assert rho(w,lam)/2<t
lo=lambda w,lam:rho(w,lam)*t
assert C*R<lo(2,F(2,3))
assert C<lo(1,F(1))
assert crude*U(19)*U(79)*R < min(lo(3,F(3,2)),lo(3,F(2,3)))
for w,lam in [(2,F(1)),(3,F(1)),(4,F(3,2)),(4,F(2,3))]:
    assert lo(w,lam)>F(3,2)
# Per-charge leaf cost when 7,19,79 forbidden.
assert 319==11*29 and 49==7*7
assert U(199)<U(319)**2 and U(249)<U(319)**3
# Per-charge leaf cost when also 31,127,199 forbidden.
assert U(799)<U(1279)**2 and U(499)<U(1279)**3 and U(1249)<U(1279)**4
lams=(F(1),F(3,2),F(2,3))
caps=(crude,U(127)*T,T)
unit=(U(319),U(319),U(1279))
expected=((13,2,8),(16,5,14),(25,30,20))
for j in range(3):
    result=[]
    for i,lam in enumerate(lams):
        for w in range(1,101):
            h=caps[j]*unit[j]**(w-(i!=0))*(R if i else 1)
            if lo(w,lam)<=min(h,F(3,2)):
                result.append(w);break
        else:raise AssertionError
    assert tuple(result)==expected[j]
    print("threshold tier",j+2,result)

base=(25,30,20)
cost=((1,2,2),(4,2,5),(13,2,8),(16,5,14),(16,5,14))
assert sum(max(b-c for b,c in zip(base,row)) for row in cost)==134
@lru_cache(None)
def save(i,c):
    if i==5:return 0
    ans=save(i+1,c)
    for t,n in enumerate(c):
        if n:
            ct=list(c);ct[t]-=1
            ans=max(ans,base[t]-cost[i][t]+save(i+1,tuple(ct)))
    return ans
for r in (1,2,3,4,5,6):
    T0=2**r
    c=(0,T0//2-1,T0//2)
    print("squarefree rank",r,"X >=",sum(x*y for x,y in zip(base,c))-save(0,c))
# Direct exhaustive modulo-5 transition table for pure odd-height rays.
assert [[(pow(2,h,5)*r-1)%5 for h in (1,3)] for r in (1,2,3)]==[[1,2],[3,0],[0,3]]
print("all checks passed")
