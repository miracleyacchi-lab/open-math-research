#!/usr/bin/env python3
"""Exact arithmetic regressions, not an exhaustive H2 proof."""
import json, math, itertools
from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter
from pathlib import Path

@lru_cache(None)
def fac(n):
    assert n>=1
    v=n; out={}; p=2
    while p*p<=v:
        while v%p==0: out[p]=out.get(p,0)+1; v//=p
        p=3 if p==2 else p+2
    if v>1: out[v]=1
    return out

def rad(n): return math.prod(fac(n))
def phi(n): return math.prod((p-1)*p**(j-1) for p,j in fac(n).items())
def divisors(n):
    out=[1]
    for p,j in fac(n).items(): out=[d*p**k for d in out for k in range(j+1)]
    return sorted(out)
@lru_cache(None)
def cycl(beta,b,d):
    v=beta**(b*d)+1
    for s in divisors(d)[:-1]:
        a=cycl(beta,b,s); assert v%a==0; v//=a
    return v

def normalized(beta,b,d): return Q(cycl(beta,b,d),beta**(b*phi(d)))

def subsets(xs):
    return itertools.chain.from_iterable(itertools.combinations(xs,k) for k in range(len(xs)+1))

def check_cycl():
    n=0; norm=0; gap=0; ordinary=0
    for b in (1,2,4,8):
        for d in range(1,202,2):
            m=b*d//rad(d); x=Q(1,5**m); f=normalized(5,b,d)
            assert Q(3,4)<=f<=Q(4,3)
            assert abs(f-1)<=x/(1-2*x)
            assert cycl(5,b,d)>2 and cycl(5,b,d)%5
            assert cycl(5,b,d)%4==2 if d==1 else cycl(5,b,d)%2==1
            ordinary+=1
            norm+=1
            eligible=[p for p,j in fac(d).items() if j==1]
            for remaining in subsets(eligible):
                if not remaining: continue
                d0=d//math.prod(remaining); r=min(remaining)
                assert b*d0//rad(d0)==m
                eps=(-1)**len(remaining); f0=normalized(5,b,d0)
                E=f/(f0**eps); s=x**r/(1-x)
                assert 0<s<=Q(1,4)
                assert 1-s<=E<=1/(1-s)
                assert abs(E-1)<=s/(1-s)<2*x**r
                # independently form omitted Möbius factors
                R=rad(d); V=set(remaining)
                E2=Q(1)
                for v in divisors(R):
                    if any(v%p==0 for p in V): E2*= (1+x**v)**((-1)**len(fac(R//v)))
                assert E==E2
                gap+=1
                for c in range(1,9):
                    for z in range(c+1):
                        target=Q(2**c,5**z)/(f0**eps)
                        H=b*phi(d0)
                        assert target.denominator<=5**(H+c+1)
                        assert target.denominator>1
                        # denominator primes come only from 5,2,A0; 2 actually absent after c>=1.
                        assert (5**(H+c)*cycl(5,b,d0))%target.denominator==0
                        n+=1
    return dict(normalized=norm,ordinary_factor_parity=ordinary,tail_splits=gap,target_denominator_checks=n)

def check_rational_gap():
    count=0
    primes=[3,7,11,13,17,19,23,29,31,37]
    for k in range(4):
        for ps in itertools.combinations(primes,k):
            F=math.prod((Q(p+1,p) for p in ps),start=Q(1))
            if F>=2: continue
            for c in range(max(1,k),5):
                for B in (1,2,5,8,25,49):
                    if any(B%p==0 for p in ps): continue
                    for A in range(B,2*B+1):
                        t=Q(A,B)
                        if t.denominator==1 and t!=2: continue
                        B0=t.denominator
                        assert abs(F-t)>=Q(1,2*B0*(4*c*B0)**(2**c-1))
                        count+=1
    return count

def check_thresholds():
    n=0; sample={}
    for c in range(1,101):
        M=((2*c+3)*2**c-c)//2
        for m in (1,2,3,M):
            for R0 in (1,3,5,15,21,35,105,385):
                H=m*phi(R0)
                E=(H+2*c+1)*2**c-c
                bound=(E+1)//m
                assert bound<=2**c*(phi(R0)+2*c+1)
                assert m*(bound+1)>=E+2
                n+=1
        if c<=5:
            R=M; seq=[]
            for k in range(3):
                R=2**c*R*(R+2*c+1); seq.append(str(M*R))
            sample[str(c)]={"M":M,"index_bounds_K1_K2_K3":seq}
    return n,sample

def v(n,p):
    t=0
    while n%p==0: n//=p; t+=1
    return t

def mr64(n):
    if n<2:return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0:return n==p
    assert n<2**64
    t=n-1; s=0
    while t%2==0:s+=1;t//=2
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        a%=n
        if a==0:continue
        x=pow(a,t,n)
        if x in (1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True

def closure(A, factor):
    pending=[]; seen=set()
    def add(n):
        for p,j in factor(n).items():
            if p in (2,5):continue
            if j!=1 or p in seen:return False
            seen.add(p);pending.append(p)
        return True
    if not add(A):return None
    while pending:
        p=pending.pop()
        if not add(p+1):return None
    return seen

def check_actual():
    # Exact small source-only forests (not actual H2 solutions), plus known balance controls.
    import sympy
    @lru_cache(None)
    def factor(n):
        out={int(p):int(j) for p,j in sympy.factorint(n).items()}
        assert math.prod(p**j for p,j in out.items())==n
        assert all(mr64(p) for p in out)
        return out
    checked=0; feasible=[]; splits=0; packetrows=[]
    for e in range(1,28):
        b=e&-e; u=e//b
        if (P:=closure(5**e+1,factor)) is None:continue
        F=math.prod((Q(p+1,p) for p in P),start=Q(1))
        if F>=2:continue
        feasible.append(e); allsets={}
        for d in divisors(u):
            A=cycl(5,b,d); S=closure(A,factor); assert S is not None and S<=P
            assert all(not S.intersection(T) for T in allsets.values()); allsets[d]=S
            c=v(A,2)+sum(v(p+1,2) for p in S)
            h=sum(v(p+1,5) for p in S); D=b*phi(d); z=D-h
            Fs=math.prod((Q(p+1,p) for p in S),start=Q(1))
            assert Q(A)*Fs==2**c*5**h
            assert 0<=z<=c and c>=1 and len(S)<=c
            m=b*d//rad(d); assert m<=((2*c+3)*2**c-c)//2
            checked+=1
            packetrows.append([e,d,c,len(S)])
            for rest in subsets([p for p,j in fac(d).items() if j==1]):
                if not rest:continue
                d0=d//math.prod(rest); r=min(rest); H=b*phi(d0)
                B=(Q(2**c,5**z)/normalized(5,b,d0)**((-1)**len(rest))).denominator
                assert all(B%p for p in S)
                assert m*r<=(H+2*c+1)*2**c-c+1
                splits+=1
        assert set().union(*allsets.values())==P
    # Individually admissible packet/core pairs, even if the full source is invalid.
    partial=[]
    for b in (1,2,4):
        for d in range(3,28//b+1,2):
            A=cycl(5,b,d); S=closure(A,factor)
            if S is None:continue
            F=math.prod((Q(p+1,p) for p in S),start=Q(1))
            if F>=2:continue
            c=v(A,2)+sum(v(p+1,2) for p in S)
            h=sum(v(p+1,5) for p in S); z=b*phi(d)-h; m=b*d//rad(d)
            assert Q(A)*F==2**c*5**h
            assert 0<=z<=c and m<=((2*c+3)*2**c-c)//2
            for rest in subsets([p for p,j in fac(d).items() if j==1]):
                if not rest:continue
                d0=d//math.prod(rest); r=min(rest); A0=cycl(5,b,d0)
                if (set(factor(A0))-{2,5}) & S:continue
                H=b*phi(d0); target=Q(2**c,5**z)/normalized(5,b,d0)**((-1)**len(rest)); B=target.denominator
                assert all(B%p for p in S)
                assert 0<abs(F-target)<4*Q(1,5**(m*r))
                assert abs(F-target)>=Q(1,2*B*(4*c*B)**(2**c-1))
                assert m*r<=(H+2*c+1)*2**c-c+1
                partial.append([b,d,d0,c,len(S)])
    known=[]
    for n in (60,87360,146361946186458562560000):
        # factor n explicitly: all factors less than 64 bits
        ff=factor(n); a,e=ff[2],ff[5]; P=set(ff)-{2,5}
        assert all(ff[p]==1 for p in P)
        assert (2**a+1)*(5**e+1)*math.prod(p+1 for p in P)==2*n
        assert closure(5**e+1,factor)<=P
        known.append([str(n),a,e])
    return dict(source_only_feasible_exponents=feasible,source_only_packets=checked,source_only_splits=splits,source_only_packet_rows=packetrows,exact_known_balance_controls=known,individually_admissible_packet_core_pairs=partial)


def check_binary_exception():
    assert pow(2,50,125)==124 and pow(2,20,125)!=1
    assert pow(2,50,41)==40 and pow(2,50,101)==100
    assert all(mr64(p) for p in (41,101)) and 42%3==102%3==0
    cores=[]
    for d in range(1,26,2):
        assert phi(d)**2>=d
        for b in (1,2,4):
            if b*phi(d)<=5:
                cores.append([b,d,cycl(2,b,d)])
    assert {(b,d) for b,d,A in cores if A in (5,25)}=={(2,1)}
    checks=0; exceptions=[]
    for b in (1,2,4,8):
        for d in range(1,202,2):
            f=normalized(2,b,d)
            assert Q(5,9)<=f<=Q(9,5) and cycl(2,b,d)>1 and cycl(2,b,d)%2
            checks+=1
    for c in range(1,21):
        for z in range(1,3*c+2):
            t=Q(5**(c-1))*Q(2)**(2-z)
            if 1<=t<=2 and t.denominator==1:
                exceptions.append([c,z,int(t)])
    assert exceptions==[[1,1,2],[1,2,1]]
    degeneracy=[]
    for r,s in ((3,5),(11,13),(29,31),(97,101),(127,131)):
        assert mr64(r) and mr64(s)
        x=Q(1,4)
        # Exactly normalized factor at b=2,d=r*s; no full source integer expanded.
        f=(1+x)*(1+x**(r*s))/((1+x**r)*(1+x**s))
        assert f<Q(5,4)
        F=Q(5,4)/f
        assert 1<F<2
        # A tiny positive scalar gap, not an example of an actual descendant forest.
        assert F-1<3*x**r
        degeneracy.append([r,s])
    return dict(binary_normalization_checks=checks,binary_small_core_values=cores,binary_integer_targets=exceptions,binary_scalar_exception_pairs=degeneracy)

if __name__=='__main__':
    report=check_cycl(); report['rational_gap_checks']=check_rational_gap()
    report['threshold_checks'],report['sample_bounds']=check_thresholds()
    report.update(check_actual()); report.update(check_binary_exception()); print(json.dumps(report,indent=2))
