"""Primary exact finite controls. Universal conclusions use the proof in README."""
from core import *
from fractions import Fraction as F
import json
flags=wheel();c=s=0;max_count_24=max_count_5=max_mom_48=max_mom_10=0
for n,a in enumerate(flags):
    if a:c+=1;s+=n
    max_count_24=max(max_count_24,24*c-5*n);max_count_5=max(max_count_5,5*c-n)
    max_mom_48=max(max_mom_48,48*s-5*n*n-96*n);max_mom_10=max(max_mom_10,10*s-n*n-70*n)
    assert 24*c<=5*n+48 and 5*c<=n+40
    assert 48*s<=5*n*n+96*n and 10*s<=n*n+70*n
assert 24*c<=5*P and 5*c<=P and 2*s-P*c<=0 and 2*s-P*c<=-2*P
assert 5**7>2**16 and 35*21<768
assert F(35,768)<F(1,21) and F(4,3)+F(1,14)<F(3,2)
# Two independent estimates used for the upper-bound constants.
assert 3**3>2**4  # ln(3)>1 is separately proved using exp(1)<3.
assert 7**3>2**8 and 8**2>9*7
# Independently compute the two possible small mixed-leaf orders.
leaf_orders=[]
for w in (4,6):
    p=2*5**w-1;assert prime(p)
    k=1;v=5%p
    while v!=1:k+=1;v=v*5%p
    leaf_orders.append((w,p,k))
assert leaf_orders==[(4,1249,624),(6,31249,1736)]
# Exact rational checks of the two contradictions in the growth argument.
assert F(5,4*16)+F(3,2*256)+F(7,65536)+F(2,4096)<F(20,21)
assert F(7,8)+F(1,32)+F(3,512)+F(7,65536)<F(20,21)
examples=[]
for K in (1,7,100,50000,10**6,10**7,10**8,10**12,10**20,10**50,10**100):
    r,prod0,nextp=rcap(K)
    assert prod0<=K<prod0*nextp
    assert prod0>=3**r
    for b in (2,4):
        r,l,A,U,B2=params(K,b)
        E=quadratic_cap(K,b);En=no_leaf_cap(K,b)
        young=F(441*(2*U+3)**2,1600)+F(21*B2,20)
        assert E<young
        examples.append(dict(K=K,b=b,r=r,l5=l,A0=A,U=U,B2=B2,E=E,no_leaf_E=En))
# Controls of the exact binary-leaf count estimate, on the first full period.
W=0;n=0;leaf_count_checks=0
for i,a in enumerate(flags):
    if not a:continue
    n+=1;W+=i
    if n>=2:assert 5*W>=12*(n-2)*(n-1)
    leaf_count_checks+=1
# Known full exact positive balances (all outside H2 e>=41).
def factor(n):
    d=2;out={}
    while d*d<=n:
        while n%d==0:out[d]=out.get(d,0)+1;n//=d
        d=3 if d==2 else d+2
    if n>1:out[n]=out.get(n,0)+1
    return out
# Avoid expensive factorization of huge numbers: full supplied control factors
# can be recovered from the small binary and five sources and exact closure.
def full_forest(src):
    todo=[p for p in factor(src) if p not in (2,5)];roots=set(todo);seen=set();M=1
    while todo:
        p=todo.pop();assert p not in seen;seen.add(p)
        f=factor(p+1);ch=[q for q in f if q not in (2,5)]
        assert all(f[q]==1 for q in ch)
        if p in roots:
            for q in ch:M*=q
        todo.extend(ch)
    return seen,roots,M
known=[]
for a,e in ((2,1),(6,1),(18,4)):
    D2,R2,M2=full_forest(2**a+1);D5,R5,M5full=full_forest(5**e+1)
    assert not D2&D5
    from math import prod
    P0=D2|D5
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P0)==2**(a+1)*5**e*prod(P0)
    X=vp(2**a+1,5)+sum(vp(p+1,5) for p in D2)
    Y=sum(vp(p+1,2) for p in D5)
    assert Y==(5**X).bit_length()-1
    # new binary upper bound: s_L <=2+sqrt(5X/12), exact conservative squared test
    n=sum((p+1)//(2*5**vp(p+1,5))==1 for p in R2)
    if n>2:assert 12*(n-2)**2<=5*X
    if e==4:
        M5=M5full//157
        assert M5==1 and e<=quadratic_cap(M5,4)
    known.append(dict(a=a,e=e,X=X,Y=Y,M2=M2,roots2=sorted(R2),roots5=sorted(R5),nonbase_M5=1))
print(json.dumps(dict(period=P,filters=FILTERS,period_count=c,period_sum=s,twice_drift=2*s-P*c,
    max_count_24=max_count_24,max_count_5=max_count_5,max_moment_48=max_mom_48,max_moment_10=max_mom_10,
    prefix_controls=P+1,leaf_count_controls=leaf_count_checks,leaf_orders=leaf_orders,examples=examples,known_balances=known),sort_keys=True,indent=2))
