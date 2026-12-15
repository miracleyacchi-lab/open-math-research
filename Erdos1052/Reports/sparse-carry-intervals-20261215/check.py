"""Exact arithmetic regression controls, not a bounded search for H2 solutions."""
from math import prod, comb
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
import random
import sympy as sp
rng=random.Random(1052)
stats=Counter()
def trim(v):
    v=list(v)
    if not v:return (0,)
    while len(v)>1 and v[-1]==0:v.pop()
    return tuple(v)
def add(p,q):return trim((p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(max(len(p),len(q))))
def sub(p,q):return add(p,tuple(-x for x in q))
def mul(p,q):
    a=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        if x:
            for j,y in enumerate(q):
                if y:a[i+j]+=x*y
    return trim(a)
def shift(p,n,c=1):return trim([0]*n+[c*x for x in p])
def mon(n):return shift((1,),n)
def plus(n):return add((1,),mon(n))
def val(p,b):
    z=0
    for x in reversed(p):z=b*z+x
    return z
def norm(p):return sum(abs(x) for x in p)
def support(p):return sum(x!=0 for x in p)
def coeff(p,i):return p[i] if 0<=i<len(p) else 0
def divide(p,b):
    r=[0]*(len(p)-1);z=0
    for i in range(len(p)-1,0,-1):z=p[i]+b*z;r[i-1]=z
    assert p[0]+b*z==0
    return trim(r)
def div_mon(p,q):
    p=list(p); ans=[0]*max(1,len(p)-len(q)+1)
    while len(p)>=len(q) and p!=[0]:
        d=len(p)-len(q);c=p[-1];ans[d]=c
        for j,y in enumerate(q):p[d+j]-=c*y
        p=list(trim(p))
    assert p==[0]
    return trim(ans)
def assert_gap(B,U,R,lo,hi,pred,budget=None):
    """Count nonzero homogeneous runs and check Jensen without floating logs."""
    runs=[];n=0
    for i in range(lo,hi):
        x=coeff(R,i)
        if pred(x):
            assert x!=0
            n+=1
            if i>lo and pred(coeff(R,i-1)) and coeff(U,i)==0:
                runs[-1]+=1
                assert coeff(R,i-1)==B*x
            else:runs.append(1)
    s=len(runs)
    if not s:return 0,0
    assert sum(B**d-1 for d in runs)<=(B-1)*norm(R)<=norm(U)
    assert B**n*s**s<=(norm(U)+s)**s
    if budget is not None:
        assert s<=budget
        assert B**n*budget**budget<=(norm(U)+budget)**budget
    return n,s
def high_check(U,R,lo,hi,B,M,block,threshold,unitpred):
    """Every homogeneous block contains a large absolute carry."""
    runs=[];r=[]
    for i in range(lo,hi):
        if i>lo and coeff(U,i)%M:
            if r:runs.append(r)
            r=[]
        assert unitpred(coeff(R,i))
        r.append(coeff(R,i))
    if r:runs.append(r)
    for run in runs:
        for p in range(0,len(run)-block+1,block):
            assert max(abs(v) for v in run[p:p+block])>=threshold
    assert hi-lo<=block*(len(runs)+F(norm(R),1)/threshold)
    return len(runs)

# Generic interval lemma and high-modulus homogeneous recurrence controls.
for _ in range(1500):
    b=rng.choice((2,3,5,7));r=[rng.randrange(-20,21) or 1]
    for i in range(rng.randint(5,55)):
        r.append(r[-1]//b if r[-1]%b==0 and rng.randrange(2) else rng.randrange(-100,101))
    r=trim(r);u=mul((-b,1),r);assert divide(u,b)==r
    assert_gap(b,u,r,0,len(r),lambda x:x!=0)
    stats['generic runs']+=1
for B,p,blockscale in ((5,2,1),(2,5,3)):
    for k in range(1,13):
        M=p**k;threshold=F(M,2*B);block=blockscale*k+1
        for _ in range(20):
            n=rng.randint(5,80);rr=[0]*n
            rr[-1]=rng.choice([1,3,7])
            if rr[-1]%p==0:rr[-1]=1
            for i in range(n-2,-1,-1):
                rr[i]=(B*rr[i+1])%M
                if rr[i]>M//2:rr[i]-=M
                if rng.randrange(7)==0:rr[i]=rng.choice([1,-1,1+M])
            U=mul((-B,1),rr)
            high_check(U,rr,0,n,B,M,block,threshold,lambda x:x%p!=0)
            stats['higher modulus runs']+=1

# Value-level source controls with correct parity, not genuine forests.
def div2(p):
    p=list(p);r=[0]*(len(p)-1)
    for i in range(len(p)-1,0,-1):
        r[i-1]=p[i]%2;p[i-1]^=r[i-1]
    assert p[0]%2==0
    return trim(r)
for m in range(1,20):
    for t in (3,5,7,9,11):
        Q=div_mon(plus(m*t),plus(m))
        fix=div2(sub(Q,(1,)))
        perturb=tuple(2*rng.randrange(-4,5) for _ in range(9))
        P=add(Q,mul((-5,1),add(fix,perturb)))
        assert val(P,5)==val(Q,5) and all(x%2==0 for x in P[1:]) and P[0]%2==1
        U=sub(mul(plus(m),P),plus(m*t));R=divide(U,5)
        n,_=assert_gap(5,U,R,m,m*t,lambda x:x%2==1,2*support(P)+1)
        assert n==m*(t-1)
        for k in (2,4,7):
            high_check(U,R,m,m*t,5,2**k,k+1,F(2**k,10),lambda x:x%2==1)
        stats['synthetic quotients']+=1
        P=add(plus(m),mul((-5,1),add((1,)*m,perturb)))
        assert val(P,5)==5**m+1 and all(x%2==0 for x in P)
        U=sub(P,plus(m));R=divide(U,5)
        n,_=assert_gap(5,U,R,0,m,lambda x:x%2==1,support(P)+1);assert n==m
        stats['synthetic full sources']+=1

# Mixed reciprocal and complementary carry, exact integer algebra.
z=sp.Symbol('z')
@lru_cache(None)
def cyclo(n):
    return trim(int(x) for x in reversed(sp.Poly(sp.cyclotomic_poly(n,z),z).all_coeffs()))
@lru_cache(None)
def dilate(P,m):
    a=[0]*(m*(len(P)-1)+1)
    for i,x in enumerate(P):a[i*m]=x
    return trim(a)
for v in (3,5,7,9,15,21,35):
    for q in (3,5,7,11,13,17):
        if v%q==0:continue
        # v may be nonsquarefree in synthetic controls, but q is coprime.
        A=cyclo(2*v);T=cyclo(2*v*q)
        assert mul(A,T)==dilate(A,q)
        assert len(T)-1>0
        for m in (1,2,3,5):
            Q=dilate(T,m);fix=div2(sub(Q,(1,)))
            P=add(Q,mul((-5,1),add(fix,(2,-4,6))))
            U=sub(P,Q);R=divide(U,5)
            n,_=assert_gap(5,U,R,0,len(Q)-1,lambda x:x%2==1,support(P)+support(T)+1)
            assert n==(len(Q)-1)//2
            U=sub(mul(dilate(A,m),P),dilate(A,m*q));R=divide(U,5)
            n,_=assert_gap(5,U,R,0,len(R),lambda x:x%2==1,support(A)*(support(P)+1)+1)
            assert n>=(len(Q)-1)//2
            stats['mixed complementary profiles']+=1

# Forest coefficient support, top-prefix expansion and arbitrary pure-run compression.
def forest_pol(cs,roots,h,w,B,D):
    pol=[None]*len(cs)
    for v in reversed(range(len(cs))):
        p=(1,)
        for u in cs[v]:p=mul(p,pol[u])
        pol[v]=sub(shift(p,w[v],2**h[v]) if B==5 else shift(p,h[v],5**w[v]),(1,))
    P=(D,)
    for v in roots:P=mul(P,pol[v])
    return P
def prefixes(cs,roots):
    def one(v):
        out=[frozenset()]
        current=[frozenset((v,))]
        for u in cs[v]:current=[a|b for a in current for b in one(u)]
        return out+current
    result=[frozenset()]
    for r in roots:result=[a|b for a in result for b in one(r)]
    return result
def verify_forest(cs,roots,h,w):
    K=len(cs);H=sum(h);X=sum(w);L=sum(not a for a in cs)
    A=prefixes(cs,roots);I=len(A)
    assert len(set(A))==I<=2**K
    paths=[]
    def path(v):
        p=[]
        while True:
            p.append(v)
            if not cs[v]:break
            for u in cs[v][1:]:path(u)
            v=cs[v][0]
        paths.append(p)
    for r in roots:path(r)
    assert len(paths)==L and sum(map(len,paths))==K and I<=prod(len(p)+1 for p in paths)
    totals=[(sum(h[i] for i in a),sum(w[i] for i in a)) for a in A]
    P=forest_pol(cs,roots,h,w,5,2)
    assert support(P)<=I and norm(P)+2<=2**(H+L+1)
    for k in (1,2,4,min(H+2,10)):
        low={b for a,b in totals if a<k-1}
        assert all(i in low for i,x in enumerate(P) if x%(2**k))
        assert len(low)<=comb(max(0,k-2)+L,L)
    PB=forest_pol(cs,roots,h,w,2,3)
    assert support(PB)<=I
    G=(1,);J=1;KG=0
    for p in paths:
        k=rng.choice((1,1,1,2,3,5));KG+=k;G=mul(G,sub((1,),mon(k)))
        blocks=0;run=False
        for v in p:
            pure=w[v]==0 and h[v]==k and len(cs[v])==1
            if not (pure and run):blocks+=1
            run=pure
        J*=1+blocks
        stats['pure run paths']+=any(w[v]==0 and h[v]==k and len(cs[v])==1 for v in p)
    GP=mul(G,PB);assert len(G)-1==KG and val(G,2)%5
    assert support(GP)<=2**L*J and norm(GP)<=3*5**X*2**L*J
    for j in (1,max(1,X//2),max(1,X)):
        D=max(a for a,b in totals if b<j)
        assert all(i<=D for i,x in enumerate(PB) if x%(5**j))
    stats['forest compressed profiles']+=1
for _ in range(1600):
    n=rng.randint(1,13);cs=[[] for i in range(n)];roots=[]
    for i in range(n):
        j=rng.randrange(-1,i)
        (roots if j<0 else cs[j]).append(i)
    h=[rng.choice((1,1,1,2,3,5)) for i in range(n)]
    w=[rng.choice((0,0,0,1,2,4)) for i in range(n)]
    verify_forest(cs,roots,h,w)

# Local genuine prime-label source forests; not global H2 witnesses.
def closure(Q,B,D):
    # D direct factor, with all remaining ordinary primes distinct outside 2,5.
    if Q%D:return None
    f=sp.factorint(Q//D)
    if any(p in (2,5) or k!=1 for p,k in f.items()):return None
    roots0=sorted(int(p) for p in f);rows={};todo=list(roots0);seen=set(todo)
    while todo:
        p=todo.pop();f=sp.factorint(p+1);h=int(f.pop(2));w=int(f.pop(5,0))
        ch=tuple(sorted(int(q) for q in f))
        if any(k!=1 or q in seen for q,k in f.items()):return None
        seen.update(ch);todo.extend(ch);rows[p]=(h,w,ch)
    if prod(F(p+1,p) for p in rows)>=2:return None
    ids={p:i for i,p in enumerate(sorted(rows,reverse=True))}
    cs=[[] for p in ids];h=[0]*len(ids);w=[0]*len(ids)
    for p,i in ids.items():h[i],w[i],ch=rows[p];cs[i]=[ids[q] for q in ch]
    return cs,[ids[r] for r in roots0],h,w
for m,t in ((1,1),(2,1),(4,1),(1,3),(2,3),(4,3),(1,5),(2,5),(3,3)):
    Q=(5**(m*t)+1)//(5**m+1) if t>1 else 5**m+1;D=1 if t>1 else 2
    f=closure(Q,5,D)
    if f is None:continue
    cs,roots,h,w=f;H=sum(h);L=sum(not v for v in cs);I=len(prefixes(cs,roots))
    P=forest_pol(cs,roots,h,w,5,D);assert val(P,5)==Q
    if t==1:
        U=sub(P,plus(m));lo=0;hi=m;s=I+1
    else:
        U=sub(mul(plus(m),P),plus(m*t));lo=m;hi=m*t;s=2*I+1
    R=divide(U,5);n,_=assert_gap(5,U,R,lo,hi,lambda x:x%2==1,s)
    assert n==hi-lo
    for k in range(1,7):
        runs=high_check(U,R,lo,hi,5,2**k,k+1,F(2**k,10),lambda x:x%2==1)
        ik=sum(sum(h[v] for v in a)<k-(D==2) for a in prefixes(cs,roots))
        assert runs<=(ik if t==1 else 2*ik)+1
    if t>1 and H>=2:assert n<2**H*(L+1)
    stats['local full and quotient forests']+=1

# Degree-visible binary carry controls with source value fixed (not actual H2).
for _ in range(800):
    a=rng.randrange(5,75)|1;j=rng.randrange(1,5);M=5**j
    d=rng.randrange(0,max(1,a-5));p0=[rng.randrange(0,M) for _ in range(d+1)]
    p0[0]+=(2**a+1-val(p0,2))%M
    z0=(2**a+1-val(p0,2))//M
    if z0<0:continue
    P=add(trim(p0),tuple(M*((z0>>i)&1) for i in range(z0.bit_length())))
    assert val(P,2)==2**a+1 and all(x%M==0 for x in P[d+1:])
    G=(1,)
    for i in range(rng.randrange(0,4)):G=mul(G,sub((1,),mon(rng.choice((1,2,3,5)))))
    kg=len(G)-1;U=mul(G,sub(P,plus(a)));R=divide(U,2)
    if d+kg<a:
        assert coeff(R,a-1)%M==(-val(G,2))%M
        assert all(coeff(R,i)%5 for i in range(d+kg,a))
        n,_=assert_gap(2,U,R,d+kg,a,lambda x:x%5!=0,support(mul(G,P))+1)
        assert n==a-d-kg
        assert high_check(U,R,d+kg,a,2,M,3*j+1,F(M,4),lambda x:x%5!=0)==1
        stats['binary visible high-modulus profiles']+=1

# Full odd-a mod-3 protected carry: synthetic exact value controls.
for _ in range(1000):
    a=rng.randrange(3,93)|1
    z0=(2**a+1)//3
    P=tuple(3*((z0>>i)&1) for i in range(z0.bit_length()))
    perturb=tuple(3*rng.randrange(-5,6) for _ in range(rng.randrange(1,a-1)))
    P=add(P,mul((-2,1),perturb))
    assert val(P,2)==2**a+1 and all(x%3==0 for x in P)
    G=(1,)
    for i in range(rng.randrange(0,5)):G=mul(G,sub((1,),mon(rng.choice((1,3,5,7)))))
    kg=len(G)-1;U=mul(G,sub(P,plus(a)));R=divide(U,2)
    assert val(G,-1)%3
    if kg<a:
        assert all(coeff(R,i)%3==(-1)**(i+1)*val(G,-1)%3 for i in range(kg,a))
        n,_=assert_gap(2,U,R,kg,a,lambda x:x%3!=0,support(mul(G,P))+1)
        assert n==a-kg
        stats['full odd-a mod3 synthetic profiles']+=1
# Genuine individual local binary root products, not actual H2 (3 may reoccur).
for a in (3,5,7,11,13,17,19,23,25,29,31):
    f=closure(2**a+1,2,3)
    if f is None:continue
    cs,roots,h,w=f;L=sum(not ch for ch in cs);X=sum(w)
    PB=forest_pol(cs,roots,h,w,2,3);assert val(PB,2)==2**a+1
    G=(1,);J=1
    def calc(v):
        global G,J
        blocks=0;run=False
        while True:
            pure=w[v]==0 and h[v]==1 and len(cs[v])==1
            if not(pure and run):blocks+=1
            run=pure
            if not cs[v]:break
            for u in cs[v][1:]:calc(u)
            v=cs[v][0]
        J*=1+blocks;G=mul(G,(1,-1))
    for r in roots:calc(r)
    assert len(G)-1==L
    GP=mul(G,PB)
    assert support(GP)<=2**L*J and norm(GP)<=3*5**X*2**L*J
    U=mul(G,sub(PB,plus(a)));R=divide(U,2);s=2**L*J+1
    if L<a:
        assert all(coeff(R,i)%3 for i in range(L,a))
        n,_=assert_gap(2,U,R,L,a,lambda x:x%3!=0,s)
        assert n==a-L and 2**(a-L)<=(4*5**X)**s
    stats['full odd-a mod3 local source controls']+=1

# Weighted divisor chain estimate, exact rational inequality.
for _ in range(3000):
    qs=sorted([rng.choice((11,13,17,19,23,29,31)) for _ in range(rng.randrange(1,9))],reverse=True)
    k=len(qs);E=4;Ns=[];Hs=[]
    for q in qs:
        N=E*(q-1);E*=q;H=2
        while N>=2**H*(H+1):H+=1
        H+=rng.randrange(3);Ns.append(N);Hs.append(H)
    Y=6+sum(Hs)
    assert prod(Ns)<2**(Y-6)*prod(H+1 for H in Hs)
    assert F((4*E)**(k+1))*F(10,11)**(2*k)<2**(2*(Y-4))*F(Y-6+k,k)**(2*k)
    stats['chain estimates']+=1
for k,v in sorted(stats.items()):print(k,v)
print('ALL CHECKS PASS')
