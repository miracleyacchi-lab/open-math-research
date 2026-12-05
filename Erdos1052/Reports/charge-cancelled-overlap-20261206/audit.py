from fractions import Fraction as Q
from math import prod,gcd,isqrt
from random import Random
from collections import Counter
import json
from sympy import factorint, primerange
rng=Random(105206)
counts=Counter()

def factors(n):
    d={};p=2
    while p*p<=n:
        while n%p==0:d[p]=d.get(p,0)+1;n//=p
        p=3 if p==2 else p+2
    if n>1:d[n]=d.get(n,0)+1
    return d

def val(n,p):
    a=0
    while n%p==0:n//=p;a+=1
    return a

def closure(rr):
    seen=set(); todo=list(rr)
    while todo:
        p=todo.pop()
        if p in seen:return None
        seen.add(p)
        for q,k in factorint(p+1).items():
            if q not in (2,5):
                if k!=1:return None
                todo.append(int(q))
    return frozenset(seen)

def F(S):return prod((Q(p+1,p) for p in S),start=Q(1))
def H(S,b):return sum(val(p+1,b) for p in S)
def roots(S):return S-{q for p in S for q in factors(p+1) if q not in (2,5)}
def M(S):return prod(roots(S))
def denom(S):
    f=F(S);m=M(S)
    assert f==Q(2**H(S,2)*5**H(S,5),m) and f.denominator==m
    counts['denominators']+=1
    return f.numerator,m

def check(D,DD,packets):
    I=D&DD; U=D-DD; V=DD-D
    _,mi=denom(I);_,md=denom(D)
    assert Q(mi)==Q(md)*F(U)/(2**H(U,2)*5**H(U,5))
    costs=[];es=[];gs=[];seen=set()
    for S,R in packets:
        assert not seen&S and S<=DD
        seen|=S
        C=S&D;A=S-D;N,m=denom(C);r,s=R.numerator,R.denominator
        g=gcd(N,r);rho=r//g
        if F(C)==R:counts['equal_omitted']+=1;continue
        err=abs(F(S)/R-1);gain=F(A)-1
        assert (r*m-s*N)%g==0 and abs(r*m-s*N)>=g
        assert abs(F(C)/R-1)==Q(abs(r*m-s*N),r*m)
        assert Q(1,rho*m)<=abs(F(C)/R-1)<=err+gain
        costs.append(rho*m);es.append(err);gs.append(gain)
        counts['gaps']+=1
        if g>1:counts['nontrivial_cancel']+=1
        if F(S)<R:counts['below_target']+=1
        else:counts['above_or_equal_target']+=1
    k=len(costs)
    if k:
        B=prod(costs); t=F(V)-1+sum(es,Q(0))
        assert sum(gs,Q(0))<=F(V)-1 and B*t**k>=k**k
        assert B<=mi*prod((r.numerator//gcd(r.numerator,F(S&D).numerator) for S,r in packets if F(S&D)!=r))
        for cutoff in [Q(1,2),Q(1,8),Q(1,32)]:
            ell=0
            while B>cutoff**(-ell):ell+=1
            j=sum(x<=cutoff/2 for x in es)
            assert sum(x>=cutoff/2 for x in gs)>=max(0,j-ell)
            counts['individual_packing']+=1
        counts['packings']+=1
        if k>=2:counts['multi_packings']+=1
        if D-DD and DD-D:counts['incomparable']+=1
    return costs,es,gs

# Local forests, not necessarily from an actual source. Compare arbitrary complete root packets.
pool=[]
for p in primerange(3,1500):
    if p==5:continue
    S=closure([int(p)])
    if S is not None and F(S)<2:pool.append(S)
forests=[]
for _ in range(600):
    ss=[];D=frozenset()
    for S in rng.sample(pool,5):
        if not D&S and F(D|S)<2:ss.append(S);D|=S
    forests.append((D,ss))
counts['local_forests']=len(forests)
for _ in range(1800):
    D,_=rng.choice(forests);DD,ss=rng.choice(forests)
    targets=[(S,rng.choice([Q(5,4),Q(8,5),Q(25,16),Q(16,25),F(S)*Q(99,100),F(S)*Q(101,100)])) for S in ss]
    check(D,DD,targets)

# Local source packets: factor actual odd quotients, retain only squarefree ordinary supply and abundance <2.
# A whole-source forest may be locally valid without satisfying E. Net charge algebra only uses these identities.
sources={2:[],5:[]}
for b in [2,5]:
    g=7-b
    for n in range(1,33):
        q0=b**n+1; fs=factorint(q0)
        if any(k!=1 for p,k in fs.items() if p!=g):continue
        rr=[int(p) for p in fs if p!=g]; D=closure(rr)
        if D is None or F(D)>=2:continue
        c=val(q0,g);X=c+H(D,g)
        assert M(D)==q0//g**c
        sources[b].append((n,D,c,X));counts['local_sources']+=1
for b,src in sources.items():
    g=7-b
    for nn,DD,cc,XX in src:
        for m in range(1,nn):
            if nn%m or (nn//m)%2==0:continue
            Q0=(b**nn+1)//(b**m+1); assert Q0*(b**m+1)==b**nn+1
            fs=factorint(Q0);S=closure([int(p) for p in fs if p!=g]);assert S is not None and S<=DD
            ci=val(Q0,g);d=nn-m;W=ci+H(S,g);h=H(S,b)
            assert h<=d
            R=Q(g**W,b**(d-h)); assert R==Q(Q0,b**d)*F(S)
            err=abs(F(S)/R-1);assert err<Q(1,b**m)
            counts['quotients']+=1
            if R==1:counts['pure_quotients_omitted']+=1;continue
            for n,D,c,X in src:
                U=D-DD;V=DD-D;I=D&DD
                costs,es,gs=check(D,DD,[(S,R)])
                assert len(costs)==1
                assert costs[0]==M(S&D)*g**(ci+H(S-D,g))
                rhs=Q(b**n+1,b**H(U,b))*F(U)*Q(g)**(XX-X)
                assert Q(costs[0])<=rhs
                assert (F(V)-1+sum(es,Q(0)))*rhs>=1
                counts['net_transfer']+=1
                if XX<=X:counts['net_nonincreasing']+=1

# Actual known E controls outside H2, with packet normalization chosen as H (nontrivial cross charges only).
actual=[]
for a,e,P in [(2,1,{3}),(6,1,{3,7,13}),(18,4,{3,7,11,13,19,37,79,109,157,313})]:
    d=closure([int(p) for p in factorint(2**a+1) if p!=5]);f=closure([int(p) for p in factorint(5**e+1) if p!=2])
    assert d is not None and f is not None and not d&f and d|f==P
    assert Q(2**a+1,2**a)*Q(5**e+1,5**e)*F(P)==2
    actual.append((a,e,d,f));counts['known_exact_E']+=1
for a,e,d,f in actual:
    for aa,ee,dd,ff in actual:
        P=d|f;PP=dd|ff;U=P-PP;V=PP-P
        packets=[];D2=D5=0
        for b,n,forest in [(2,aa,dd),(5,ee,ff)]:
            g=7-b;c=val(b**n+1,g)
            # Entire-source factor, normalized at own charge. This is an exact valid packet, not a small-error claim.
            W=c+H(forest,g)
            if not W:continue
            R=Q(g**W);packets.append((forest,R))
            if b==2:D2+=c+H(forest-P,g)
            else:D5+=c+H(forest-P,g)
        costs,es,gs=check(P,PP,packets);k=len(costs)
        if k:
            B=Q(2**a+1,2**a)*Q(5**e+1,5**e);BB=Q(2**aa+1,2**aa)*Q(5**ee+1,5**ee)
            assert F(V)==B*F(U)/BB
            R_P=M(P);den=Q(R_P)*F(U)*5**D2*2**D5/Q(2**H(U,2)*5**H(U,5))
            assert prod(costs)<=den
            assert (F(V)-1+sum(es,Q(0)))**k*den>=k**k
            assert (B*(F(U)-1)+(B-1)+sum(es,Q(0)))**k*den>k**k
            counts['joint_actual_comparisons']+=1

# Independent integer common-factor gap stress tests, including large shared cross charges.
for _ in range(12000):
    g=2**rng.randrange(20)*5**rng.randrange(20)
    r0,n0,m,s=[rng.randrange(1,1000) for _ in range(4)]
    r=g*r0;n=g*n0;delta=r*m-s*n
    if delta:
        assert abs(delta)>=g and delta%g==0
        counts['integer_gap']+=1
        assert Q(g,r*m)<=abs(Q(n*s,r*m)-1)
    x=Q(rng.randrange(-100,200),rng.randrange(1,100));y=Q(rng.randrange(100,200),100)
    assert abs(x/y-1)<=abs(x-1)+(y-1)
    counts['relative_gap']+=1
print(json.dumps(dict(counts),sort_keys=True,indent=2))
