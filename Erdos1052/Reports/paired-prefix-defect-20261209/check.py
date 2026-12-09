#!/usr/bin/env python3
"""Exact controls for paired source-prefix bound; no claim of H2 witnesses."""
from collections import Counter
from fractions import Fraction as F
from math import prod
import json


def clog(n,b):
    assert n>=1 and b>=2
    k,p=0,1
    while p<n:
        p*=b; k+=1
    return k


def vp(n,p):
    assert n>0
    h=0
    while n%p==0:
        n//=p; h+=1
    return h


def factors(n):
    out={}; p=2
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1; n//=p
        p=3 if p==2 else p+2
    if n>1: out[n]=out.get(n,0)+1
    return out


def closure(Q):
    todo=[]; seen=set()
    for p,k in factors(Q).items():
        if p not in (2,5):
            if k!=1: return None
            todo.append(p)
    while todo:
        p=todo.pop()
        if p in seen: return None
        seen.add(p)
        for q,k in factors(p+1).items():
            if q not in (2,5):
                if k!=1: return None
                todo.append(q)
    return sorted(seen)


def test_forest(beta,N,S,counts):
    gamma=7-beta
    Qsrc=beta**N+1
    direct=vp(Qsrc,gamma)
    own=sum(vp(p+1,beta) for p in S)
    cross=direct+sum(vp(p+1,gamma) for p in S)
    Z=N-own
    if Z<0: return
    allF=prod((F(p+1,p) for p in S), start=F(1))
    T=F(gamma**cross,beta**Z)
    assert T==(1+F(1,beta**N))*allF
    if not 1<T<2: return
    r=len(S)
    C=clog((10 if beta==5 else 20)*(r+1)**2,beta)
    z=Z; Q=gamma**cross; R=1; roots=set(); W=0;H=0
    rows=[]
    for i,p in enumerate(S):
        d=Q-beta**z
        assert d>0
        assert Q==gamma**(cross-W)*R
        assert F(Q,beta**z)==T/prod((F(q+1,q) for q in S[:i]),start=F(1))
        h=vp(p+1,beta); w=vp(p+1,gamma)
        J=(p+1)//(beta**h*gamma**w); M=gamma**w*J
        children=set(factors(J))
        assert children<=roots and J==prod(children)
        assert Q%M==0 and p+1==M*beta**h
        Qnext=(Q//M)*p
        znext=z+h
        dnext=Qnext-beta**znext
        assert dnext>0 and dnext==beta**h*d-Q//M
        assert (d+M*dnext)%beta**min(z,h)==0
        remF=prod((F(q+1,q) for q in S[i:]),start=F(1))
        assert d==beta**z*((1+F(1,beta**N))*remF-1)
        assert d<=F(2*r*beta**z,p+1)+2*F(beta**z,beta**N)
        if h>=2 or (beta==5 and h>=1):
            assert M*d<=4*r*F(beta**z,beta**h)
        assert h<=z+C
        rows.append((z,h,M,d,dnext))
        counts['actual_rows']+=1
        R=R//J*p; roots-=children; roots.add(p); W+=w;H+=h
        Q=Qnext;z=znext
    assert z==N and Q==Qsrc and Q-beta**z==1
    for i,(z,h,M,d,dnext) in enumerate(rows[:-1]):
        zz,hh,_,dd,_=rows[i+1]
        assert zz==z+h and dd==dnext
        assert z+h+hh<=3*z+3*C
        if h>=2 and hh>=2:
            assert beta**min(z,h)<=d+M*dnext
            assert d+M*dnext <= (10 if beta==5 else 20)*(r+1)**2*max(F(beta**z,beta**h),F(beta**(2*z),beta**hh))
        counts['actual_pairs']+=1
    assert N+2*C <= 2**(r%2)*3**(r//2)*(Z+2*C)
    if beta==5:
        Y=cross-1; X=Z
        assert r<=Y
        CY=clog(10*(Y+1)**2,5)
        assert N+2*CY<=2**(Y%2)*3**(Y//2)*(X+2*CY)
    counts['admitted_local_sources']+=1


def abstract_pairs(counts):
    # Necessary integer inequalities, not necessarily realizable prime forests.
    # First check the logical exponent optimization on all small exponents.
    for z in range(0,61):
        for C in range(1,8):
            for h in range(z+C+1):
                for hh in range(z+h+C+1):
                    if min(h,hh)<=1 or min(z,h)<=max(z-h,2*z-hh)+C:
                        assert z+h+hh<=3*z+3*C
                        counts['abstract_exponent_cases']+=1
    # Independently check the exact divisibility identity, sign, and derived
    # pair inequalities on synthetic positive integer prefix states.
    for beta in (2,5):
        for z in range(1,7):
            for h in range(1,8):
                for d in range(1,151):
                    Q=beta**z+d
                    for M in range(1,51):
                        if Q%M: continue
                        dn=beta**h*d-Q//M
                        if dn<=0: continue
                        assert (d+M*dn)%beta**min(z,h)==0
                        assert d+M*dn>0
                        counts['abstract_divisibility_cases']+=1
                        # Impose the necessary tail bounds and small-h bound.
                        for r in (2,3,7):
                            C=clog(20*(r+1)**2,beta)
                            if h>z+C:continue
                            if h>=2 and M*d>4*r*F(beta**z,beta**h):continue
                            for hh in range(2,min(11,z+h+C+1)):
                                if dn>4*r*F(beta**(z+h),beta**hh): continue
                                if h>=2:
                                    assert beta**min(z,h)<=d+M*dn
                                    assert d+M*dn<=20*(r+1)**2*max(F(beta**z,beta**h),F(beta**(2*z),beta**hh))
                                assert z+h+hh<=3*z+3*C
                                counts['abstract_pair_cases']+=1


def main():
    counts=Counter()
    for beta in (2,5):
        # The largest numbers tested here are 2^36+1 and 5^16+1.
        for n in range(1,(36 if beta==2 else 16)+1):
            counts['source_inputs']+=1
            S=closure(beta**n+1)
            if S is not None:
                counts['valid_closures']+=1
                test_forest(beta,n,S,counts)
    for a,e in ((2,1),(6,1),(18,4)):
        A=closure(2**a+1);B=closure(5**e+1)
        assert A is not None and B is not None and not set(A)&set(B)
        P=A+B
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
        test_forest(2,a,A,counts);test_forest(5,e,B,counts)
        counts['known_E_outside_H2']+=1
    abstract_pairs(counts)
    examples=[]
    for X in (17,20,40,100):
        Y=(5**X).bit_length()-1
        C=clog(10*(Y+1)**2,5)
        new=2**(Y%2)*3**(Y//2)*(X+2*C)-2*C
        old=5**X*(X+clog(3*X+1,5)-1)
        examples.append(dict(X=X,Y=Y,C=C,old_bound=str(old),new_bound=str(new)))
    print(json.dumps(dict(counts=dict(sorted(counts.items())),examples=examples,pass_all=True),indent=2))


if __name__=='__main__':main()
