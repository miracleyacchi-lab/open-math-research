from fractions import Fraction as F
from random import Random
from itertools import permutations
from collections import Counter

A=F(1,25); b=F('0.04001'); l=F('0.127'); y0=F('0.335'); lam=F('0.43')
eps=F(1,10**6); B=F('0.167'); B2=F('0.16001'); K=10**6
counts=Counter()

def margin(slope,constant=0):
    assert slope>0 and slope*K>constant, (slope,constant)
    counts['exact_margin']+=1

# All real exponent inequalities are proved by positive affine margins for k>=K.
margin(b-A-eps)
margin(F('4.17')*(1-A)-4-10*eps)
margin(B-A*F('4.17')-eps)
margin(B2-4*A-eps,8*A)
margin(1-b-y0-l-y0-B2) # independent pair, both roots small
margin(y0-2*b-2*l,4) # independent pair, second root large
margin(1-b-l-b,1) # positive first-row congruence, small root
margin(1-b-l-l-B2,1)
margin(l-b,2) # C below both moduli
margin(1-b-F('0.79')-B2)
margin(1-2*b-2*F('0.21'),3) # congruence lower bound for imbalanced pair
margin(1-b-A*(3+b)-(1-A)*(1-l)-eps,(1-A)+7*A)
margin(1-b-4*A-(1-2*A)*(1-l)+A*l-eps,(1-2*A)+8*A)
margin(1-lam-2*b,1)
margin(1-2*lam-b-(2*A+eps),1)
margin(1-b-2*lam,1)
margin(1-lam-B)
margin(1-lam-2*b,5)
margin(1-lam-B,1)
margin(lam*(3-b-lam)-1,1)
margin(1-b-B,2) # leaf remains
margin(1-b-(b+B),5) # consumed pure leaf
margin(1-b-2*b,6)
# k' bounds in cases where half the initial or intermediate relative gap survives.
margin((1-A)*2-1-eps, 2*(1-A))
margin(3*(1-A)-2-eps,0)

def prime(n):
    if n<2: return False
    if n%2==0: return n==2
    t=3
    while t*t<=n:
        if n%t==0: return False
        t+=2
    return True

def isgood(d,k,D):
    return d>0 and d**25<=D**25*(1<<k)

def independent(C,q,r,h,j):
    Q=C*q*r; k=Q.bit_length()-1; d=Q-(1<<k)
    H=1<<h; J=1<<j; p=H*q-1; s=J*r-1
    d1=H*d-C*r; d2=J*d1-C*p; n=k+h+j
    assert C*p*s==(1<<n)+d2
    assert (J*d-C*q)*d1==C*(1<<k)+d*d2
    assert (q*d2+J*d-C*q)%(1<<min(h,k))==0
    assert (q*r*d2-d)%(1<<min(h,j,k))==0
    assert (d2-C)%(1<<min(h,j,k))==0
    assert (q*d1+d)%(1<<min(h,k))==0
    # Swapped intermediate, same final product.
    assert H*(J*d-C*q)-C*s==d2
    counts['independent_identities']+=1
    if d1>0 and d2>0:
        counts['positive_independent']+=1
        # Necessary bound used in proof. Exact version for any D
        # with log2(2D) <= k/1e6 is only meaningful for large k.
        if all(v<100000 for v in (q,r,p,s)) and all(prime(v) for v in (q,r,p,s)) and len({q,r,p,s})==4:
            counts['distinct_prime_local_independent']+=1
        for D in (1,2,16):
            if isgood(d,k,D) and isgood(d2,n,D):
                counts['good_endpoint_independent']+=1
        if d2==C and C==1 and h>=2 and j>=2:
            assert not (p>3 and s>3 and prime(p) and prime(s))
            counts['plus_power_parity_controls']+=1

def nested(C,q,h,j):
    Q=C*q; k=Q.bit_length()-1; d=Q-(1<<k); H=1<<h; J=1<<j
    d1=H*d-C; d2=J*d1-C; p=H*q-1; s=J*p-1; n=k+h+j
    assert C*s==(1<<n)+d2
    assert q*d2+(J+1)*d==H*J*q*d-(J+1)*(1<<k)
    assert (q*d2+(J+1)*d)%(1<<min(h+j,k))==0
    assert (q*d1+d)%(1<<min(h,k))==0
    counts['nested_identities']+=1
    if min(d1,d2)>0:
        counts['positive_nested']+=1
        if all(v<100000 for v in (q,p,s)) and all(prime(v) for v in (q,p,s)):
            counts['prime_local_nested']+=1
        for D in (1,2,16):
            if isgood(d,k,D) and isgood(d2,n,D): counts['good_endpoint_nested']+=1
    if h+j<=k and d2>0:
        assert C*(J+1)<=d*d*(J+1)+q*d*d2
        counts['same_ray_cofactor']+=1

def leaf_nested(Q,h,j,c):
    k=Q.bit_length()-1; d=Q-(1<<k); H=1<<h; J=1<<j
    p=H-1; d1=H*d-Q; d2=J*d1-Q//c
    assert (Q//c)*(J*c*p-1)==(1<<(k+h+j))+d2
    assert c*d2+(J*c+1)*d==H*J*c*d-(J*c+1)*(1<<k)
    assert (c*d2+(J*c+1)*d)%(1<<min(h+j,k))==0
    counts['leaf_nested_identities']+=1

def test_finite_walks():
    # A predecessor state, if any, is unique for each successor <= A.
    for co in range(1,128,2):
        pred={}
        for d in range(1,co+1,2):
            for h in range(1,(2*co).bit_length()+1):
                nd=(1<<h)*d-co
                if 1<=nd<=co:
                    assert nd not in pred
                    pred[nd]=(d,h)
                    assert ((nd+co)&-(nd+co))==1<<h
                    counts['unique_predecessor_edges']+=1
    for q in range(3,100,2):
        if not prime(q): continue
        for h in range(1,8):
            for j in range(1,8):
                p=0
                for t in range(1,q+1):
                    p=((p*(1<<h)-1)*(1<<j)-1)%q
                    if p==0: break
                else: raise AssertionError('affine return')
                counts['affine_return']+=1

rng=Random(1052)
for i in range(12000):
    C=2*rng.randrange(1,40)+1; q=2*rng.randrange(1,180)+1; r=2*rng.randrange(1,180)+1
    if q==r:r+=2
    h=rng.randrange(1,20); j=rng.randrange(1,20)
    independent(C,q,r,h,j)
    nested(C,q,h,j)
    leaf_nested(C*q,h,j,C)
# Exact Q=2^k+1 product identities: deliberately composite synthetic controls.
for t in (3,7,17,31,61,127,251,509,997,2003):
    q=(1<<t)+1; r=(1<<(2*t))-(1<<t)+1
    for i in range(-2,4):
        for j in range(-2,4):
            independent(1,q,r,max(1,2*t+i),max(1,t+j))
            nested(r,q,max(1,2*t+i),max(1,t+j))
            leaf_nested(q*r,max(2,3*t+i),max(1,t+j),q)
    counts['exact_plus_power_starts']+=1
# Some explicitly selected local prime fixtures (not full H2 solutions).
for q in (7,11,13,19,31):
    for r in (7,11,13,19,31):
        if q==r:continue
        for h in range(1,7):
            for j in range(1,7):
                independent(1,q,r,h,j)
# Full exact E examples outside assigned H2.
for a,e,P in ((2,1,[3]),(6,1,[3,7,13]),(18,4,[3,7,11,13,19,37,79,109,157,313])):
    from math import prod
    assert ((1<<a)+1)*(5**e+1)*prod(p+1 for p in P)==(1<<(a+1))*5**e*prod(P)
    D2=set(); todo=[p for p in P if ((1<<a)+1)%p==0]
    while todo:
        p=todo.pop(); assert p not in D2;D2.add(p);todo.extend(q for q in P if (p+1)%q==0)
    D5=set(P)-D2
    def v(n,p):
        r=0
        while n%p==0:n//=p;r+=1
        return r
    X=v((1<<a)+1,5)+sum(v(p+1,5) for p in D2);Y=sum(v(p+1,2) for p in D5)
    for order in permutations(D2):
        S=set();Q=5**X;k=Y;d=Q-(1<<k);front=set();K5=X
        if not all(all(q in order[:i] for q in D2 if (p+1)%q==0) for i,p in enumerate(order)):continue
        counts['actual_orders']+=1
        for p in order:
            h=v(p+1,2);w=v(p+1,5);children={q for q in D2 if (p+1)%q==0}
            assert children<=front
            C=5**w*prod(children)
            assert Q%C==0 and p==(1<<h)*C-1
            d=(1<<h)*d-Q//C; k+=h; Q=Q//C*p;front=(front-children)|{p};K5-=w
            assert Q==(1<<k)+d and d>0 and Q==5**K5*prod(front)
            counts['actual_prefix_rows']+=1
        assert k==a and d==1
    counts['full_E_outside_H2']+=1

test_finite_walks()
print(dict(sorted(counts.items())))
