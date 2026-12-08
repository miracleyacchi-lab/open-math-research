"""Exact regression for periodic-phase reduction; not a proof of general fixed-e finiteness."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random
import json
import sympy as sp

rng=Random(1052202612081456)
c=Counter()

def v(n,p):
    assert n != 0
    r=0
    while n%p==0:n//=p;r+=1
    return r

def affine(word):
    A,B=1,0
    for h in word:A,B=(1<<h)*A,(1<<h)*B+1
    return A,B

def suffix(word,H):
    rem=H;i=len(word)-1;rev=[]
    while rem>word[i]:
        rev.append(word[i]);rem-=word[i];i=(i-1)%len(word)
    rev.append(rem)
    return list(reversed(rev)),word[i]-rem,word[i:]+word[:i]

def phase(W):return Q(5**W,1<<(5**W).bit_length()-1)

def check(p,H,W,word,k,check_orbit=True):
    A,B=affine(word);D=(A-1)*p-B
    assert D>0 and v(D,2)>H
    F=Q((1<<H)*5**W,p)
    assert 1<F<2
    g,eta,rot=suffix(word,H);G,C=affine(g);Ar,Br=affine(rot)
    assert G==1<<H and A==Ar
    b=(p+C)//G
    assert p==G*b-C and 1<=b<=5**W
    assert b==(p+G-1)//G and (b%2==1)==(eta==0)
    assert b*2>5**W
    delta=(A-1)*b-(1<<eta)*Br
    assert D==G*delta
    M=(1<<g[0])*b-1
    assert 3<=M<=p
    z0=Q(C,G*b);z=Q((1<<eta)*Br,(A-1)*b)
    assert 0<z0<=z<=Q(2,M+1)<=2*z0
    V=A**k;theta=Q(B,A-1)
    q=V*(p-theta)+theta
    zhat=z-(z-z0)/V
    assert q.denominator==1 and 0<z0<=zhat<=z<1
    assert Q((1<<H)*5**W*V,q)==Q(5**W,b)/(1-zhat)
    assert F*Q(p*(A-1),D)==Q(5**W,b)/(1-z)
    c['exact_suffix_and_phase_factorizations']+=1
    if check_orbit:
        # Check the actual arithmetic implication k < least prime of M
        # in prime-word fixtures, never infer primality from this test.
        assert k<min(sp.factorint(M))
        if b&(b-1):assert k<min(q for q in sp.factorint(b) if q!=2)
        assert z<=Q(2,k+2) and 1/(1-z)-1<=Q(2,k)
        if k>=5**W:
            assert b&(b-1)==0 and Q(5**W,b)==phase(W)
        if W==0:assert F-1<=Q(2,k) and z<=2*(F-1)/F
        c['repetition_size_controls']+=1
    return z,zhat,b

# Synthetic arithmetic controls: first shortened step ends at a Mersenne prime.
# The remaining labels are not asserted prime, and these are not exact E models.
for _ in range(900):
    W=rng.randrange(0,6);b=1<<((5**W).bit_length()-1);j=rng.choice([13,17,19,31]);u=j-v(b,2)
    if u<=0:continue
    eta=0 if W==0 else rng.randrange(1,5)
    word=[u+eta]+[rng.randrange(1,12) for _ in range(rng.randrange(0,5))]
    g=word[:];g[0]-=eta
    H=sum(g);G,C=affine(g);p=G*b-C
    if p%5==0 or not 1<Q((1<<H)*5**W,p)<2:continue
    k=rng.randrange(1,min(1000,(1<<j)-1))
    z,zhat,bb=check(p,H,W,word,k)
    assert bb==b
    c['synthetic_dyadic_seed_controls']+=1
    if k>=5**W:c['synthetic_long_controls']+=1

# Genuine local prime trees with unique ordinary supply. Search local block words;
# a genuine local block need not be a true source or an H2 solution.
@lru_cache(None)
def closure(p):
    if p in (2,5) or not sp.isprime(p):return None
    fac=sp.factorint(p+1);H=fac.pop(2,0);W=fac.pop(5,0);S={p}
    for q,k in fac.items():
        if k!=1:return None
        T=closure(int(q))
        if T is None or S&T[2]:return None
        H+=T[0];W+=T[1];S.update(T[2])
    assert Q((1<<H)*5**W,p)==prod(Q(q+1,q) for q in S)
    return H,W,frozenset(S)

words=list(product((1,2,3,5,7,9),repeat=1))+list(product((1,2,3,5,7,9),repeat=2))+list(product((1,3,5),repeat=3))
local=[];pure=[];examples=[]
for p in map(int,sp.primerange(3,20000)):
    T=closure(p)
    if T is None:continue
    H,W,S=T
    if W==0:pure.append(T)
    if not 1<Q((1<<H)*5**W,p)<2:continue
    for word in words:
        A,B=affine(word);D=(A-1)*p-B
        if v(D,2)<=H:continue
        seen=set(S);x=p;k=0
        for _k in range(5):
            ok=True
            for h in word:
                x=(1<<h)*x-1
                if x in seen or x==5 or not sp.isprime(x):ok=False;break
                seen.add(x)
            if not ok:break
            k+=1
        c['genuine_local_mu_positive_candidates']+=1
        if k==0:continue
        check(p,H,W,word,k)
        c['genuine_local_periodic_controls']+=1
        if k>=2:c['genuine_local_multiple_period_controls']+=1
        if k>=max(5**W,8):c['genuine_local_long_controls']+=1
        if len(examples)<6:examples.append(dict(p=p,H=H,W=W,word=list(word),k=k))

# Uniform pure tail test on disjoint genuine pure complete forests, including
# large genuine Mersenne leaves. All comparisons are exact rational ones.
for h in (3,5,7,13,17,19,31,61,89,107,127):
    p=(1<<h)-1
    assert sp.isprime(p)
    pure.append((h,0,frozenset([p])))
for _ in range(600):
    S=set()
    for H,W,U in rng.sample(pure,min(40,len(pure))):
        if not S&U:S.update(U)
    for m in range(1,21):
        tail=sum((Q(1,p) for p in S if p>1<<m),Q(0))
        assert tail<=Q(2*m+2,1<<m)
        c['genuine_pure_tail_controls']+=1

# The no-carry implication and exact rational separation, with arbitrary
# synthetic positive W partitions; these are identities, not E witnesses.
for _ in range(10000):
    X=rng.randrange(1,81);Y=(5**X).bit_length()-1
    WA=rng.randrange(X+1);cuts=sorted([0,WA]+[rng.randrange(WA+1) for _ in range(rng.randrange(0,8))]);ws=[b-a for a,b in zip(cuts,cuts[1:])]
    VA=sum((5**w).bit_length()-1 for w in ws);s=X-WA;y=Y-VA
    assert y>=0
    Tp=Q(5**s,1<<y)
    assert Tp==phase(X)/prod(phase(w) for w in ws)
    if Tp>1:
        assert s>=1 and y==(5**s).bit_length()-1 and Tp==phase(s)<2
        c['no_carry_positive_controls']+=1
        R=2*rng.randrange(1,10000)+1
        n=(Tp.numerator*R-1)//Tp.denominator
        F0=Q(n,R)
        assert F0<Tp and Tp-F0>=Q(1,(1<<y)*R)
        c['rational_gap_controls']+=1
    else:c['no_carry_nonpositive_controls']+=1
    if WA==X:assert Tp<=1
    c['phase_partition_controls']+=1

# Exact finite-product and explicit threshold controls.
for _ in range(2500):
    zs=[Q(rng.randrange(0,20),rng.randrange(50,200)) for _ in range(rng.randrange(1,20))]
    assert prod(1-z for z in zs)>=1-sum(zs)
    c['product_controls']+=1
for X in range(1,101):
    for l in range(0,51):
        R=1<<l;m=8*(X+l+2);K=1<<(m+2)
        E=Q(4*m+4,1<<m)+Q(2*X,K)
        assert K>=5**X
        assert 2*(E+Q(1,1<<m))<Q(1,R*(1<<(3*X)))
        assert 2*(E+Q(1,1<<m))<Q(1,3*(1<<(3*X)))
        c['explicit_threshold_controls']+=1

# General high-phase cover: no periodicity assumption. Verify the laminar
# selection and witness on disjoint actual prime trees under F<T_X.
# These local forests are not asserted to arise from an exact source.
def cover_test(S,X,c0):
    Wtot=sum(v(p+1,5) for p in S)
    F=prod(Q(p+1,p) for p in S)
    assert Wtot==X-c0 and F<phase(X)
    high=[]
    for p in S:
        H,W,U=closure(p)
        assert U<=S
        if Q((1<<H)*5**W,p)>phase(W):high.append((p,W,U))
    selected=[(p,W,U) for p,W,U in high if not any(U<V for q,Z,V in high)]
    seen=set();WA=0;VA=0
    for p,W,U in selected:
        assert not (seen&U)
        seen.update(U);WA+=W;VA+=(5**W).bit_length()-1
    assert seen==set().union(*(U for p,W,U in high))
    XP=X-WA;YP=(5**X).bit_length()-1-VA
    assert XP>=1 and YP==(5**XP).bit_length()-1
    assert phase(X)==prod(phase(W) for p,W,U in selected)*phase(XP)
    carry=(5**(X-c0)).bit_length()-1+(5**c0).bit_length()-1 < (5**X).bit_length()-1
    if c0==0 or carry:
        witnesses=[q for q in S-seen if v(q+1,5)>0]
        assert witnesses
        for q in witnesses:
            for p in S:
                H,W,U=closure(p)
                if q in U:
                    assert Q((1<<H)*5**W,p)<phase(W)
                    b=(p+(1<<H)-1)//(1<<H)
                    assert b>(1<<((5**W).bit_length()-1)) and b&(b-1)
        c['low_phase_witness_controls']+=1
    c['high_phase_cover_controls']+=1

alltrees=[closure(int(p)) for p in sp.primerange(3,20000) if closure(int(p)) is not None]
for _ in range(1200):
    S=set()
    for H,W,U in rng.sample(alltrees,5):
        if not S&U and prod(Q(p+1,p) for p in S|U)<2:S.update(U)
    Wtot=sum(v(p+1,5) for p in S)
    F=prod(Q(p+1,p) for p in S)
    for c0 in (0,1,2):
        X=Wtot+c0
        if X>=1 and F<phase(X):cover_test(S,X,c0)
# Direct exact-E controls, with the fixed five-source removed.
for n in (60,87360,146361946186458562560000):
    fs=sp.factorint(n);a=fs.pop(2);e=fs.pop(5);P=set(map(int,fs))
    assert all(k==1 for k in fs.values())
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    D2=set().union(*(closure(int(p))[2] for p in sp.factorint(2**a+1) if p!=5))
    D5=P-D2;X=e-sum(v(p+1,5) for p in D5);c0=v(2**a+1,5)
    assert prod(Q(p+1,p) for p in D2)==phase(X)/Q(2**a+1,2**a)
    cover_test(D2,X,c0)
    c['genuine_E_controls_outside_H2']+=1

c['genuine_local_long_controls']+=0
print(json.dumps({'counts':dict(sorted(c.items())),'genuine_local_examples':examples},indent=2,sort_keys=True))
