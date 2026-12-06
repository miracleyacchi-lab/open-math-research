from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, prod, isqrt
import json
import sympy as sp

counts = Counter()

@lru_cache(None)
def factor(n):
    return {int(p): int(k) for p,k in sp.factorint(n).items()}

def v(n,p):
    k=0
    while n%p==0: n//=p; k+=1
    return k

def Q(m,q):
    return ((1 << (m*q))+1)//((1 << m)+1)

def pure_rows(m,q):
    d=m*(q-1)
    prefix=[2*k*m+j for k in range((q-1)//2) for j in range(m)]
    assert sum(1<<h for h in prefix)==(1<<d)-Q(m,q)
    hs=[y-x for x,y in zip(prefix,prefix[1:]+[d])]
    p=Q(m,q); labels=[]
    for h in hs:
        labels.append(p)
        assert v(p+1,2)==h  # next label is odd
        p=(p+1)>>h
    assert p==1
    assert labels[-1]==(1<<(m+1))-1
    assert labels[-m:]==[1+(1<<(j+1))*((1<<m)-1) for j in reversed(range(m))]
    assert all(Q(m,j) in labels for j in range(3,q+1,2))
    return labels

allowed={(1,3),(1,5),(1,7),(2,3)}
# Proof-specific exact proper-divisor witnesses, not probable-prime testing.
for m in range(1,81):
    for q in range(3,42,2):
        labels=pure_rows(m,q)
        if (m,q) in allowed:
            assert all(p>=3 and all(p%k for k in range(2, isqrt(p)+1)) for p in labels)
            counts['pure_admitted']+=1
        else:
            if q>=9:
                p=Q(m,9); f=Q(m,3)
            elif m==1:
                raise AssertionError('all small m=1 are allowed')
            elif m==2:
                p=Q(2,5); f=5
            elif m%2:
                p=(1<<(m+1))-1; f=3
            elif m==4:
                p=121; f=11
            elif m==6:
                p=253; f=11
            elif m==8:
                p=511; f=7
            elif m%5==0:
                p=Q(m,3); f=(1<<(2*m//5))-(1<<(m//5))+1
            else:
                j=next(j for j in range(10) if (1+pow(2,j+1,11)*(pow(2,m,11)-1))%11==0)
                p=1+(1<<(j+1))*((1<<m)-1); f=11
            assert p in labels and 1<f<p and p%f==0
            counts['pure_composite_witness']+=1
        counts['pure_word_checks']+=1

# D_i=1 numerator plateau, with exact factorization certificate.
for m in range(1,101):
    for t in range(1,9):
        q=3+6*t; B=(1<<m)+1; power=1<<(m*q)
        y=(power+B-1)//B
        assert y==Q(m,q) and y%2==1 and 1<Q(m,3)<y and y%Q(m,3)==0
        counts['unit_plateau_traps']+=1

@lru_cache(None)
def phi(n):
    return int(sp.totient(n))

def trap(D):
    k=D.bit_length(); delta=2*D-(1<<k)
    j=1
    while (delta<<j)<=D: j+=1
    s=k+j; R=(1<<(j+1))-1
    assert 1<=j<=k-1 and 3<=R<2*D
    assert ((1<<s)+D-1)//D==R
    return s,R

def check_trap_mod(E,R,P,s,threshold):
    assert gcd(2,E*R)==1 and pow(2,P,E*R)==1
    assert ((1<<s)+E-1)//E==R
    # Shift to a very high exponent without forming the huge power.
    vv=s+max(1,(threshold-s)//P+1)*P
    assert vv>threshold and vv>=(E*R).bit_length()
    for t in (0,1,3):
        v2=vv+t*P
        rem=pow(2,v2,2*E*R)
        assert ((rem+E-1)//E)%(2*R)==R
        counts['modular_composite_traps']+=1

for D0 in range(3,152,2):
    s,R=trap(D0); K=D0*R
    for m in range(1,25):
        B=(1<<m)+1; E=B*D0
        ell=D0.bit_length(); threshold=max(3*m,m+6*ell+6)
        if m>=s:
            P=2*m*phi(K)*gcd(B,K)
            assert P<=2*m*K*K<8*m*D0**4
            check_trap_mod(E,R,P,m+s,threshold)
            counts['large_m_plateaus']+=1
        else:
            s2,R2=trap(E); P=phi(E*R2)
            assert E<2*D0**3 and P<8*D0**6
            check_trap_mod(E,R2,P,s2,threshold)
            counts['small_m_plateaus']+=1

# Check the terminal-cofactor upper-bound arithmetic without expanding n=50D^6.
for D in range(3,20002,2):
    ell=D.bit_length(); M=3*D**2+2*ell+2
    assert M<=4*D**2
    # 9m+6ell+6 + 8m*(81/80)D^4 + 8*(729/728)D^6, m<=M
    ub=9*M+6*ell+6+Fraction(8*M*81*D**4,80)+Fraction(8*729*D**6,728)
    assert ub<50*D**6
    counts['constant_checks']+=1

@lru_cache(None)
def tree(p):
    fs=factor(p+1)
    ch=tuple(sorted(q for q in fs if q not in (2,5)))
    if any(fs[q]!=1 for q in ch): raise ValueError('repeated child')
    S={p}
    for q in ch:
        ss, _=tree(q)
        if S&ss: raise ValueError('repeated label')
        S|=ss
    return frozenset(S),ch

def paths(p):
    _,ch=tree(p)
    if not ch:
        yield [(p,1,1)]
    else:
        for q in ch:
            J=prod(x for x in ch if x!=q)
            for P in paths(q): yield [(p,q,J)]+P

def check_path(m,q,P):
    n=m*q; d=n-m; source=Q(m,q); Bm=(1<<m)+1; p0=P[0][0]
    C=source//p0; assert C*p0==source
    H=0; D=C; A=1; B=0; F=Fraction(1); rows=[]
    for p,child,J in P:
        h=v(p+1,2); w=v(p+1,5); M=(1<<h)*5**w*J
        assert M*child==p+1 and p0==A*p-B and D*(1<<H)==C*A
        F*=Fraction(p+1,p)
        rows.append((D,H,h,w,p))
        for j in range(h):
            y=p if j==0 else (p+1)>>j
            assert y%2==(j==0)
            vv=n-H-j; vlow=d-H-j
            if vv>=1:
                assert y==((1<<vv)+Bm*D-1)//(Bm*D)
                counts['numerator_ceil_checks']+=1
            if 1<=vlow<=m:
                assert y==((1<<vlow)+D-1)//D
                counts['low_quotient_ceil_checks']+=1
        B+=A; A*=M; D*=5**w*J; H+=h
        counts['rows']+=1
    assert D*(1<<H)==source*F
    assert n<=50*D**6
    if D==1: assert (m,q) in allowed; counts['actual_local_pure_paths']+=1
    else:
        assert m<=3*D**2+2*D.bit_length()+2
        for Di,Hi,hi,wi,p in rows:
            if Di==1:
                assert not any(1<=d-Hi-j<=m for j in range(hi))
        T=max(3*m,m+6*D.bit_length()+6)
        if n>T: counts['nonempty_high_intervals']+=1
        if C==1: counts['nonpure_unit_initial_cofactor']+=1
    counts['local_paths']+=1
    return D,H

for n in range(3,43):
    for m in range(1,n//3+1):
        if n%m or n//m%2==0: continue
        q=n//m; source=Q(m,q); counts['quotient_inputs']+=1
        for p,k in factor(source).items():
            if p in (2,5) or k!=1: continue
            try: tree(p)
            except ValueError: continue
            for P in paths(p): check_path(m,q,P)

# Actual exact balances, disjoint prime-power packets. The 5-source in these
# three controls has odd part 1; no claim of 5-source aggregate coverage.
for a,e in [(2,1),(6,1),(18,4)]:
    ordinary=set(); D2=set()
    for beta,n in ((2,a),(5,e)):
        for p,k in factor(beta**n+1).items():
            if p in (2,5): continue
            assert k==1
            S,_=tree(p); assert not ordinary.intersection(S); ordinary.update(S)
            if beta==2: D2.update(S)
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in ordinary)==2**(a+1)*5**e*prod(ordinary)
    X=v(2**a+1,5)+sum(v(p+1,5) for p in D2)
    b=1<<v(a,2); u=a//b; union=set(); Wsum=Rsum=0; left=Fraction(1)
    for q,k in factor(u).items():
        for i in range(1,k+1):
            n=b*q**i; m=n//q; source=Q(m,q); S=set(); maxH=0
            for p,ex in factor(source).items():
                if p==5: continue
                assert p!=2 and ex==1
                T,_=tree(p); assert not S.intersection(T); S.update(T)
                maxH=max(maxH,max(check_path(m,q,P)[1] for P in paths(p)))
            assert not union.intersection(S); union.update(S)
            H=sum(v(p+1,2) for p in S); W=v(source,5)+sum(v(p+1,5) for p in S)
            R=H-maxH; assert R>=0
            assert max(Fraction(1),Fraction(n,50))<=2**(6*R)*5**(6*W)
            left*=max(Fraction(1),Fraction(n,50)); Rsum+=R; Wsum+=W
            counts['actual_packet_checks']+=1
    assert union<=D2 and Wsum<=X and left<=2**(6*Rsum)*5**(6*X)
    counts['known_exact_E_controls']+=1

counts["nonempty_high_intervals"] += 0
print(json.dumps({'status':'PASS','scope':'Exact integer/Fraction regressions; local prime-tree paths from n<=42, modular traps tested separately; not a proof by testing or H2 solution','counts':dict(sorted(counts.items()))},indent=2,sort_keys=True))
