"""Exact regression for strict quotient cuts and universal five-packet budgets.
Finite tests supplement, not replace, the mathematical proof.
"""
from fractions import Fraction as F
from math import prod
from itertools import combinations, product
from functools import lru_cache
from random import Random
from sympy import factorint, divisors, mobius, totient, isprime

@lru_cache(None)
def fac(n):
    return tuple((int(p),int(k)) for p,k in factorint(n).items())

def val(n,p):
    assert n
    k=0
    while n%p==0:n//=p;k+=1
    return k

def abundance(P):
    return prod((F(p+1,p) for p in P),start=F(1))

def forest(n):
    stack=[]; P={}; roots=[]
    for p,k in fac(n):
        if p in (2,5):continue
        if k!=1:return None
        stack.append(p);roots.append(p)
    while stack:
        p=stack.pop()
        if p in P:return None
        cs=[]
        for q,k in fac(p+1):
            if q in (2,5):continue
            if k!=1:return None
            cs.append(q)
        P[p]=(val(p+1,5),val(p+1,2),tuple(cs))
        stack.extend(cs)
    return P,tuple(roots)

def packet(b,d):
    n=F(1)
    for j in divisors(d):
        n*=F(5**(b*int(j))+1)**int(mobius(d//int(j)))
    assert n.denominator==1
    return n.numerator

def verify_cut(P,roots,A,signs,Q=None,D=None,m=None,t=None):
    ep=dict(zip(A,signs));hidden=set()
    def descend(p):
        assert p not in hidden
        hidden.add(p)
        for q in P[p][2]:descend(q)
    for p in A:descend(p)
    def ev(p):
        if p in ep:return ep[p]
        h,w,cs=P[p]
        return 5**h*2**w*prod(ev(q) for q in cs)-1
    R=prod(ev(p) for p in roots)
    H=sum(P[p][0] for p in hidden); W=sum(P[p][1] for p in hidden)
    HV=sum(P[p][0] for p in P.keys()-hidden);WV=sum(P[p][1] for p in P.keys()-hidden)
    r=signs.count(-1);j=sum(ep.get(p)==-1 for p in roots)
    assert R%2 and (R<0)==(r%2==1)
    assert abs(R)<=2**(r-j+WV)*5**HV
    flips=sum(p in ep and (p-ep[p])%4!=0 for p in roots)
    assert R%4==prod(roots)*(-1)**flips%4
    parent={q:p for p,(_,_,cs) in P.items() for q in cs}
    T=10**9
    for p in A:
        h=val(p-ep[p],5)
        v=p
        while v in parent:
            v=parent[v];h+=P[v][0]
        T=min(T,h)
    if Q is None:return 0
    assert prod(roots)==Q
    assert (Q-R)%5**T==0
    if T>=1 and r%2 and abundance(P)<2:
        k=min(t-1,(T-1)//m)
        C=sum((-5**m)**i for i in range(k+1))
        assert (R-C)%5**T==0 and abs(R)>5**T
        assert T+H<=D-1
        K=W-r+j
        if K==0:assert R%4==1 and abs(R)>3*5**T
        return 1
    return 0

# Exact alternating residues, including parity/mod-4 and all negative shifts tested.
res=0
for m,t in product(range(1,15),range(3,16,2)):
    D=m*(t-1);Q=(5**(t*m)+1)//(5**m+1)
    for T in range(1,D+4):
        k=min(t-1,(T-1)//m); C=sum((-5**m)**i for i in range(k+1));M=5**T
        assert (Q-C)%M==0 and abs(C)<=M//5
        assert C%4==(1 if k%2==0 else 0)
        for j in range(1,9):
            R=C-j*M
            if R%2==0:continue
            assert -R>M
            if R%4==1:assert -R>3*M
            res+=1
# Synthetic signed cuts (labels need not be prime); only norm and mod4 are tested.
rng=Random(1052);syn=0
for _ in range(800):
    P={};roots=[]
    for i in range(rng.randint(2,10)):
        for _attempt in range(100):
            take=rng.sample(roots,rng.randint(0,min(3,len(roots))))
            h=rng.randrange(4);w=rng.randint(1,4)
            p=5**h*2**w*prod(take)-1
            if p>1 and p not in P:break
        else:continue
        P[p]=(h,w,tuple(take));roots=[q for q in roots if q not in take]+[p]
    A=[]
    def walk(p):
        if rng.randrange(3)==0 or not P[p][2]:A.append(p)
        else:
            for q in P[p][2]:walk(q)
    for p in roots:walk(p)
    if A:
        signs=tuple(rng.choice((-1,1)) for p in A)
        verify_cut(P,roots,A,signs);syn+=1

# Exact phase ranges and small-leaf rational estimates.
lo,hi=F(119,144),F(144,119)
x=F(1,5);s=x**3/(1-x*x)
assert (1-s)/(1+x)==lo and (1+x)/(1-s)==hi
x=F(1,25);s=x**3/(1-x*x)
assert F(24,25)<(1-s)/(1+x)<(1+x)/(1-s)<F(25,24)
phases=[(w,u) for w in range(1,7) for u in range(-2,7) if lo<F(2**w)*F(5)**(-u)<2*hi]
assert phases==[(1,0),(3,1),(5,2)]
assert F(10,9)*F(40,39)**3<F(32,25)/F(25,24)
assert F(28,25)*F(349,350)*F(1249,1250)>F(25,24)
assert F(32,25)/F(119,100)<F(8,7)
assert F(32,31)<F(32,25)/hi
assert F(20,19)*F(500,499)*F(18962,18961)<F(32,25)/hi
small=[]
for w in range(1,6):
    for h in range(5):
        p=2**w*5**h-1
        if p<79 and isprime(p) and p not in (2,5):small.append(p)
assert sorted(set(small))==[3,7,19,31]
# Bounds for every leaf with w<=5, no3/7/19/31 and w+h odd.
mins={1:1249,2:499,3:199,4:79,5:799}
for w,pmin in mins.items():
    assert F(2,pmin+1)<=F(w,160)
    for h in range(12):
        p=2**w*5**h-1
        if (w+h)%2 and p not in (3,7,19,31) and p<pmin:
            assert not isprime(p)
# 7 and 31 cannot be actual five roots: ord_7=6, ord_31=3.
assert pow(5,3,7)==6 and pow(5,6,7)==1 and pow(5,2,7)!=1
assert pow(5,3,31)==1 and pow(5,1,31)!=1 and pow(5,2,31)!=1
# All-size normalization checks over small exponent packets; not an exponent proof.
norm=0;local_q=local_cuts=valid_full=valid_pkt=0
for b,d in product((1,2,4),range(3,32,2)):
    Q=packet(b,d);D=b*int(totient(d)); f=F(Q,5**D)
    assert Q%10==1 and lo<f<hi
    if b>=2 or d!=prod(p for p,k in fac(d)):
        assert F(24,25)<f<F(25,24)
    if int(mobius(prod(p for p,k in fac(d))))==-1:assert f<1
    elif b==1 and d==prod(p for p,k in fac(d)):
        assert f>F(119,100)
    norm+=1
for e in range(1,31):
    full=forest(5**e+1)
    if full is None or abundance(full[0])>=2:continue
    valid_full+=1; b=e&-e;v=e//b
    for d in divisors(v):
        d=int(d)
        if d==1:continue
        Q=packet(b,d); P,roots=forest(Q)
        D=b*int(totient(d)); H=sum(z[0] for z in P.values());W=sum(z[1] for z in P.values())
        assert Q*abundance(P)==5**H*2**W
        assert W>=7 and D-H>=3
        valid_pkt+=1
for m,t in product(range(1,8),range(3,16,2)):
    if m*t>30:continue
    Q=(5**(m*t)+1)//(5**m+1); data=forest(Q)
    if data is None:continue
    P,roots=data
    if abundance(P)>=2:continue
    D=m*(t-1);local_q+=1
    # Check strict cut lemma even if local Q cannot extend to full E.
    for r in range(1,min(4,len(P))+1):
        for A in combinations(P,r):
            def desc(p):return {p}.union(*(desc(q) for q in P[p][2]))
            if sum(len(desc(p)) for p in A)!=len(set().union(*(desc(p) for p in A))):continue
            for signs in product((-1,1),repeat=r):
                if signs.count(-1)%2:local_cuts+=verify_cut(P,roots,A,signs,Q,D,m,t)
# Three known exact E controls outside H2.
for a,e in [(2,1),(6,1),(18,4)]:
    B,rb=forest(2**a+1);C,rc=forest(5**e+1)
    assert not B.keys()&C.keys()
    P=B.keys()|C.keys()
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
print('negative_residue_controls',res)
print('synthetic_signed_norm_controls',syn)
print('phase_signatures',phases)
print('cyclotomic_normalizations',norm)
print('admissible_full_five_sources',valid_full)
print('nonbase_packets_in_admissible_full_sources',valid_pkt)
print('local_odd_quotients',local_q)
print('actual_strict_odd_cut_checks',local_cuts)
print('known_E_outside_H2',3)
print('PASS')
