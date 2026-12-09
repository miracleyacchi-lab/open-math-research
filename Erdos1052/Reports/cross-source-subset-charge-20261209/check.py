from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from functools import lru_cache
from random import Random
from sympy import factorint, divisors

@lru_cache(None)
def fac(n):
    return tuple((int(p),int(v)) for p,v in factorint(n).items())

def v(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k

def abundance(S):
    return prod((F(p+1,p) for p in S),start=F(1))

@lru_cache(None)
def closure(n):
    Q=[]; used=set()
    for p,k in fac(n):
        if p in (2,5):continue
        if k!=1:return None
        Q.append(p)
    while Q:
        p=Q.pop()
        if p in used:return None
        used.add(p)
        for q,k in fac(p+1):
            if q in (2,5):continue
            if k!=1:return None
            Q.append(q)
    return frozenset(used)

def intervals(beta,N):
    ds=[int(g) for g in divisors(N) if (N//g)%2]
    for g,n in combinations(ds,2):
        if n%g or (n//g)%2==0:continue
        Q=(beta**n+1)//(beta**g+1)
        assert (beta**g+1)*Q==beta**n+1
        S=closure(Q)
        assert S is not None
        H=sum(v(p+1,beta) for p in S)
        gamma=7-beta
        c=v(Q,gamma)+sum(v(p+1,gamma) for p in S)
        z=n-g-H
        f=F(Q,beta**(n-g)); A=abundance(S); T=F(gamma**c,beta**z) if z>=0 else F(gamma**c*beta**(-z))
        assert f==F(1+F(1,beta**n),1+F(1,beta**g))
        assert T==f*A
        assert F(beta,beta+1)<f<1
        yield (g,n,Q,S,c,z,f,A,T)

def families(beta,N):
    rows=list(intervals(beta,N))
    for k in range(min(4,len(rows))+1):
        for ls in combinations(rows,k):
            Q=prod(row[2] for row in ls)
            if (beta**N+1)%Q:continue
            S=frozenset().union(*(row[3] for row in ls))
            assert sum(len(row[3]) for row in ls)==len(S)
            c=sum(row[4] for row in ls); z=sum(row[5] for row in ls)
            f=prod((row[6] for row in ls),start=F(1))
            A=abundance(S); T=prod((row[8] for row in ls),start=F(1))
            assert T==f*A
            if A>=2:continue
            if f>F(1,2):assert z>=0 and c>=0 and (c==0)==(z==0)
            baselines=[row[0] for row in ls]
            if len(set(baselines))==len(baselines) and baselines:
                G=min(baselines)
                assert 1-f < sum((F(1,beta**g) for g in baselines),F(0)) <= F(beta,beta-1)*F(1,beta**G)
            yield ls,S,c,z,f,A,T

def audit_match(B,V):
    # B=(x,z,f2,F2,T2), V=(y,u,f5,F5,T5)
    x,z,f,A,T=B; y,u,k,C,U=V
    if f*k<=F(1,2) or A*C>=2:return False,False
    assert F(1,2)<T*U<2
    if x==u or y==z:assert x==u and y==z
    if x>u:assert z-y>=2*(x-u)
    if x<u:assert y-z>=2*(u-x)
    positive=x==u and x>0
    if positive:
        assert T*U==1 and (T<1<U or U<1<T)
        assert z>=1 and z<=3*x+1
    return True,positive

binary=[];five=[]
for beta,limit,arr in ((2,45,binary),(5,24,five)):
    for N in range(1,limit+1):
        S=closure(beta**N+1)
        if S is not None and abundance(S)<2:
            arr.append((N,S,list(families(beta,N))))
actual_pairs=actual_family_pairs=actual_matches=actual_nonempty=0
for a,B,bs in binary:
    for e,V,vs in five:
        if B&V or abundance(B)*abundance(V)>=2:continue
        actual_pairs+=1
        for ls,S,x,z,f,A,T in bs:
            for rs,R,y,u,k,C,U in vs:
                ok,pos=audit_match((x,z,f,A,T),(y,u,k,C,U))
                if ok:
                    actual_family_pairs+=1;actual_matches+=pos;actual_nonempty+=bool(ls and rs)
                    if pos:
                        if T<1:assert 1-T<sum((F(1,2**r[0]) for r in ls),F(0))
                        else:assert 1-U<sum((F(1,5**r[0]) for r in rs),F(0))
# Known full balances, not H2.
for a,e in ((2,1),(6,1),(18,4)):
    B=closure(2**a+1); V=closure(5**e+1); P=B|V
    assert not B&V
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
# Arithmetic-only phase pairs, including positive matches; not actual forests.
profiles2=[];profiles5=[]
for c in range(9):
    for z in range(28):
        for f in (F(2,3),F(3,4),F(4,5),F(7,8),F(15,16),F(1)):
            T=F(5**c,2**z); A=T/f
            if 1<=A<2:profiles2.append((c,z,f,A,T))
        for f in (F(5,6),F(9,10),F(24,25),F(99,100),F(1)):
            T=F(2**z,5**c); A=T/f
            if 1<=A<2:profiles5.append((z,c,f,A,T))
models=matches=0
for B,V in product(profiles2,profiles5):
    ok,pos=audit_match(B,V);models+=ok;matches+=pos
# Prefix packing on small sequences; count every pair with disjoint nonzero interval sums.
packing=0
for r,s in product(range(1,4),repeat=2):
    for a,b in product(product(range(1,6),repeat=r),product(range(1,6),repeat=s)):
        P=[0];Q=[0]
        for x in a:P.append(P[-1]+x)
        for y in b:Q.append(Q[-1]+y)
        dP={x-y for x,y in combinations(P,2)};dQ={x-y for x,y in combinations(Q,2)}
        if dP&dQ:continue
        sums={p+q for p,q in product(P,Q)}
        assert len(sums)==(r+1)*(s+1)<=sum(a)+sum(b)+1
        packing+=1
# Local bounded-charge obstruction: asymmetric thresholds, random positive increments.
local=0; rng=Random(1052)
for K,L in product(range(1,31),repeat=2):
    r,s=2*L-1,2*K-1
    for _ in range(5):
        P=[0];Q=[0]
        for i in range(r):P.append(P[-1]+rng.randint(1,K))
        for j in range(s):Q.append(Q[-1]+rng.randint(1,L))
        assert (r+1)*(s+1)>P[-1]+Q[-1]+1
        dp={y-x for x,y in combinations(P,2)};dq={y-x for x,y in combinations(Q,2)}
        common=dp&dq
        assert common and 1<=min(common)<=min(r*K,s*L)
        local+=1
print('admissible_binary_sources',len(binary))
print('admissible_five_sources',len(five))
print('disjoint_local_source_pairs',actual_pairs)
print('actual_quotient_family_pairs',actual_family_pairs)
print('nonempty_both_actual_family_pairs',actual_nonempty)
print('positive_actual_matches',actual_matches)
print('known_exact_E_outside_H2',3)
print('synthetic_phase_pair_controls',models)
print('synthetic_positive_matches',matches)
print('synthetic_prefix_packing_controls',packing)
print('local_asymmetric_charge_packing_controls',local)
print('PASS')
