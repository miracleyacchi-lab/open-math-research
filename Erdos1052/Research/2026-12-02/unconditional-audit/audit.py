"""Exact diagnostics. These are composite-label relaxations, NOT solutions of H2."""
import json
from math import prod, gcd
from fractions import Fraction
from collections import Counter
D=(5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38)
R=(2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32)
def strip(x):
    h=t=0
    while x%2==0:x//=2;h+=1
    while x%5==0:x//=5;t+=1
    return x,h,t

def chain(n):
    r,h0,t0=strip(n); q=r; vertices=[]
    while q>1:
        child,h,t=strip(q+1)
        vertices.append((q,h,t,child))
        q=child
    return r,h0,t0,vertices

def filters(a,e):
    return (e>=41 and (e%2==0 or e%6==1) and all(e%(2*d)!=d for d in D)
       and a%6 not in (3,5) and a%10!=5 and a%14!=7
       and all(a%(1<<(r+1))!=(1<<r) for r in R)
       and e%8!=0 and all(e%p for p in (11497,18013,11071)))

def seed(a,e):
    r,w2,w5,v2=chain((1<<a)+1)
    b=e&-e; C=5**b+1
    fs=[chain(C),chain((5**e+1)//C)]
    v5=[v for _,_,_,vs in fs for v in vs]
    assert w2==0 and sum(h for _,h,_,_ in fs)==1 and all(t==0 for _,_,t,_ in fs)
    H2=sum(h for _,h,_,_ in v2);H5=sum(h for _,h,_,_ in v5)
    T2=sum(t for _,_,t,_ in v2);T5=sum(t for _,_,t,_ in v5)
    P=[p for p,_,_,_ in v2+v5]
    assert len(P)==len(set(P)) and all(p>1 and gcd(p,10)==1 for p in P)
    assert all(p+1==(1<<h)*5**t*c and h>=1 and strip(p+1)==(c,h,t) for p,h,t,c in v2+v5)
    X=w5+T2;Y=H5
    assert H2+H5==a and w5+T2+T5==e
    assert (1<<Y)<5**X<(1<<(Y+1))
    assert ((1<<a)+1)*(5**e+1)*prod(p+1 for p in P)==(1<<(a+1))*5**e*prod(P)
    assert max(P)<(1<<a)+1 or max(P)==(1<<a)+1
    return {'a':a,'e':e,'X':X,'Y':Y,'H2':H2,'H5':H5,'T2':T2,'T5':T5,'source5_valuation':w5,'N2':len(v2),'N5':len(v5),'all_exponent_filters':filters(a,e)},set(P)

def audit_family(a0,e,steps=3):
    s,P=seed(a0,e);a=a0;rows=[]
    for j in range(1,steps+1):
        old=a; Q=(1<<(2*a))-(1<<a)+1
        assert ((1<<a)+1)*Q==(1<<(3*a))+1
        # Incremental affine recurrence, including the exact telescope.
        p=(1<<(a+1))-1;first=p;count=0;bad5=0;prev=None;new=[]
        assert p>max(P)
        for i in range(a):
            if i==0:assert p+1==1<<(a+1)
            else:assert p+1==2*prev
            assert p>1 and p%2==1
            if p%5==0:bad5+=1
            new.append(p);count+=1;prev=p;p=2*p-1
        assert prev==Q and count==a and len(set(new))==a and not (set(new)&P)
        # All product factors telescope, no giant full product is needed.
        assert Fraction((1<<(3*a))+1,1<<(3*a))*Fraction(1<<(2*a),Q)==Fraction((1<<a)+1,1<<a)
        P.update(new);a*=3
        rows.append({'j':j,'a':a,'new_labels':count,'labels_divisible_by_5':bad5,'all_exponent_filters':filters(a,e),'all_labels_coprime_to_10':all(gcd(p,10)==1 for p in P)})
    return {'seed':s,'extensions':rows}

if __name__=='__main__':
    result={'status':'RELAXED_IDENTITIES_ONLY_NOT_H2','families':[audit_family(838,142),audit_family(840,142)],'scope':'First family retains formal exponent filters and bare balance but introduces 5-divisible composite labels. Second retains genuine local 2,5 valuations and distinct 5-free odd labels but fails the original dyadic filter. Neither is a genuine solution; no unconditional bound or counterexample to H2.'}
    print(json.dumps(result,sort_keys=True,indent=2))
