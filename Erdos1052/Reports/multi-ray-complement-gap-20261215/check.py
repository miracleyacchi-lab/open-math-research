from fractions import Fraction as F
from math import prod,gcd,isqrt
from functools import lru_cache
import random
rng=random.Random(1052)
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def vp(n,p):
    v=0
    while n%p==0:n//=p;v+=1
    return v
def make_ray():
    q=rng.choice([p for p in range(3,150) if prime(p) and p!=5]);ps=[q];ms=[]
    mult=[2**h*5**w for h in range(1,5) for w in range(3)]
    for _ in range(4):
        cand=[(m,m*ps[-1]-1) for m in mult if m*ps[-1]-1<=10**7 and m*ps[-1]-1!=5 and prime(m*ps[-1]-1)]
        if not cand:break
        m,p=rng.choice(cand);ms.append(m);ps.append(p)
    return ps,ms
def tails(ms):
    t=[F(0)]*(len(ms)+1)
    for j in range(len(ms)-1,-1,-1):t[j]=(1+t[j+1])/ms[j]
    return t
# Test the stronger local gap with actually attained valid-prefix product L,
# without constructing the potentially enormous universal (2Q)^(Q*p).
def shadow(ps,ms,ideal):
    t=tails(ms);Q=ideal.denominator;p=ps[0];delta=ideal-t[0]
    assert delta>0 and gcd(Q,10)==1
    a=p-ideal;assert a.numerator%10==0
    if ideal>1:
        assert delta>=F(1,Q)
        return Q,1,0
    M=1;j=0
    for m in ms:
        assert 0<ideal<=1
        ni=m*ideal-1
        if ni>1:
            assert delta>=F(1,Q*(2*Q+1)*M)
            break
        assert ni>0 and m<=2*Q
        r=ideal.numerator;s=ni.numerator
        assert ideal.denominator==ni.denominator==Q
        assert gcd(r,10)==gcd(s,10)==1
        assert 2**vp(s+Q,2)*5**vp(s+Q,5)==m
        M*=m;ideal=ni;j+=1
    else:
        assert delta>=F(1,Q*M)
    assert j<=Q*p
    return Q,M,j

tests=zero_tail=valid_steps=0
for _ in range(280):
    b=rng.randint(2,5);rays=[];used=set()
    while len(rays)<b:
        ps,ms=make_ray()
        if used.intersection(ps):continue
        used.update(ps);rays.append((ps,ms,tails(ms)))
    alphas=[ps[0]-t[0] for ps,ms,t in rays];Z=prod(alphas)
    D=rng.choice([1,3,7,9,11,13,21,39])
    # Choose a smooth saturated C giving E>1. These are exact
    # arithmetic control forests, NOT actual unitary perfect numbers.
    candidates=[2**h*5**w for h in range(1,50) for w in range(1,24) if F(2**h*5**w,D)<Z]
    C=max(candidates);E=Z/F(C,D);assert E>1
    for i,(ps,ms,t) in enumerate(rays):
        inds=[l for l in range(b) if l!=i]
        cuts={l:rng.randrange(len(rays[l][0])) for l in inds}
        P=prod(rays[l][0][cuts[l]] for l in inds)
        Ms=prod(prod(rays[l][1][:cuts[l]]) for l in inds)
        Q=D*P;beta=F(C*Ms,Q)
        assert beta.denominator==Q
        assert beta/alphas[i]==prod(1-rays[l][2][cuts[l]]/rays[l][0][cuts[l]] for l in inds)/E
        d=alphas[i]-beta
        Q0,L,j=shadow(ps,ms,F(ps[0])-beta);assert Q==Q0
        S=sum((rays[l][2][cuts[l]]/rays[l][0][cuts[l]] for l in inds),F(0))
        N=sum((F(1,rays[l][0][cuts[l]+1]+1) for l in inds if cuts[l]+1<len(rays[l][0])),F(0))
        src=1-1/E
        assert S<=2*N
        assert F(1,ps[0]*Q*(2*Q+1)*L)<=d/ps[0]<=src+S<=src+2*N
        tests+=1;valid_steps+=j;zero_tail+=N==0
print('multi-ray exact independent-cut controls:',tests,'valid shadow steps:',valid_steps,'all complement tails finished:',zero_tail)

@lru_cache(None)
def factors(n):
    d=2;out={}
    while d*d<=n:
        while n%d==0:out[d]=out.get(d,0)+1;n//=d
        d+=1 if d==2 else 2
    if n>1:out[n]=out.get(n,0)+1
    return out
@lru_cache(None)
def closure(p):
    P={p}
    for q,k in factors(p+1).items():
        if q in (2,5):continue
        if q==5 or k!=1:return None
        Q=closure(q)
        if Q is None or P.intersection(Q):return None
        P.update(Q)
    return frozenset(P)
def abundance(P):return prod(F(p+1,p) for p in P)
def active(P):
    ch={q for p in P for q in factors(p+1) if q not in (2,5)}
    assert ch<=P
    return set(P)-ch

fixed=set(closure(3))|set(closure(313))
sel={7,13,103}
ps=[7,13,103];ms=[2,8]
assert all(prime(p) for p in sel|fixed) and not fixed&sel and closure(103)==sel
choices=[(p,closure(p)) for p in range(7,5000) if p!=5 and prime(p) and closure(p) is not None and not (fixed|sel).intersection(closure(p))]
controls=branches=0
for _ in range(100):
    comp=set(fixed)
    for __ in range(rng.randrange(1,5)):
        _,c=rng.choice(choices)
        if not comp.intersection(c) and abundance(comp|set(c)|sel)<2:comp.update(c)
    Fcomp=abundance(comp)
    E=F(2)/abundance(comp|sel);assert E>1
    alpha=F(7)-tails(ms)[0]
    assert alpha==F(8)*Fcomp*E/2
    branches+=any(len([q for q in factors(p+1) if q not in (2,5)])>=2 for p in comp)
    for B in sorted(comp):
        pref={p for p in comp if p<=B}|fixed
        A=prod(active(pref));r=len(active(pref))
        f=abundance(pref);D0=A*f;assert D0.denominator==1
        beta=F(8)*f/2;assert beta.denominator==A
        Q,L,j=shadow(ps,ms,F(7)-beta);assert Q==A
        tail=Fcomp/f
        lhs=F(1,7*A*(2*A+1)*L)
        assert lhs<=(alpha-beta)/7<=1-1/E+1-1/tail
        rest=comp-pref
        if rest:
            P=min(rest);k=0
            while 5**(k+1)<=P+1:k+=1
            bound=F(2*r+4*k+7,P-1)
            assert 1-1/tail<=bound
            assert k*k<=P and bound*bound*P<=4*(2*r+11)**2
            assert lhs<=1-1/E+bound
        else:assert tail==1 and lhs<=1-1/E
        controls+=1
print('arbitrary complement prefix controls:',controls,'forests with branch:',branches)
assert tests and controls and branches
print('PASS; no controls are asserted to be actual H2 solutions or rational infinite products')
