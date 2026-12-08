"""Exact critical-count controls for the new sqrt cap and opposite-parity bands.

These checks do not establish universal geometric detection. Its proof is
the separately reviewed symbolic source. Only changed arithmetic boundaries,
critical carries and the original number of points are checked here.
"""
from pathlib import Path
from fractions import Fraction
from math import isqrt
import hashlib
import json

HERE = Path(__file__).resolve().parent

def ceildiv(x, y):
    assert y > 0
    return -(-x // y)

def cap(a):
    s = (a-1)//2
    rho = s-1
    t = min((1+isqrt(4*rho-3))//2, (rho-14)//3)
    g = rho+t-((a+rho+t)%4)
    return s, rho, t, g

def Z(a, g):
    s = (a-1)//2
    assert (a+g)%4 == 0
    return a*s*s-((a+g)//4)*(a+2*s-2)

def M(a, g):
    s = (a-1)//2
    return s+2*ceildiv(Z(a,g),g)

def theta(a, g):
    return Fraction(a*(a-2)**2,2*g)-Fraction(a-2,2)

def rank_count(a,m):
    return ceildiv(a*m*m,a+2*m-2)

def critical(a,m,h):
    assert (m-h)%2 == 0
    q=(m-h)//2
    r=rank_count(a,m)
    k=r-a*q
    nu=2*h-a+2
    g=4*k-a*nu
    D=a+2*m-2
    sigma=r*D-a*m*m
    C=a*(a-2)**2
    assert 0<=sigma<D
    assert g*D==C+4*sigma
    assert 0<g and g%4==(-a*nu)%4
    assert Fraction(C,D)<=g<Fraction(C,D)+4
    return q,r,k,g,sigma

def main():
    dimensions=list(range(49,516,2))+[1001,2001,10001,100001]
    counters=dict(dimensions=0,cap_levels=0,critical_samples=0,
                  opposite_border_samples=0,contiguous_band_samples=0)
    examples=[]
    for a in dimensions:
        counters["dimensions"]+=1
        s,rho,t,G=cap(a)
        C=a*(a-2)**2
        Gold=rho+s%4
        G3=s-3-((s-3-a)%4)
        assert t*(t-1)<rho and 3*t+13<rho
        assert G>=Gold>=G3+2>0 and 5*G<3*a
        start=M(a,G)
        assert start%2==s%2 and theta(a,G)<=start<theta(a,G)+2
        assert M(a,Gold)>=start and M(a,G3+2)>=start
        assert (start-s)//2>s*s
        if rho>=32:
            assert t==(1+isqrt(4*rho-3))//2
            # t > sqrt(rho)-1; 2G > a+sqrt(2a-6)-11.
            assert (t+1)**2>rho
            assert 2*G-a+11>0
            assert (2*G-a+11)**2>2*a-6
        for g in range((-a)%4,G+1,4):
            counters["cap_levels"]+=1
            q0=ceildiv(Z(a,g),g)
            m0=s+2*q0
            assert 4*Z(a,g)==C-g*(2*a-3)
            assert theta(a,g)<=m0<theta(a,g)+2
            assert theta(a,g)>m0-2
            levels=[m0,m0+2,m0+4]
            if g>4:
                drop=M(a,g-4)
                levels += [drop-2,drop,drop+2]
            for m in levels:
                q,r,k,actual,slack=critical(a,m,s)
                assert actual<=g
                assert actual*q-Z(a,actual)==slack
                assert k<=a and k-1<=(s-1)**2
                assert q>s*s
                counters["critical_samples"]+=1
                target=m+1
                _,rt,kt,gt,_=critical(a,target,s+1)
                step=rt-r
                assert step in (s,s+1)
                assert gt==actual+4*step-2*a
                assert (gt==actual+2)==(step==s+1)
                if step==s+1:
                    excess=2*r-s*(2*m-s)
                    assert excess==2*q+2*k-s*s>0
                    assert r+(s+1)==rank_count(a,target)
                    counters["opposite_border_samples"]+=1
            if g>2:
                lo=m0
                hi=ceildiv(C-(a-2)*(g-2),2*(g-2))-1
                assert Fraction(hi)<theta(a,g-2)<=hi+1
                # Both ends and first few parity transitions of the exact band.
                probes=set([lo,lo+1,lo+2,lo+3,hi,hi-1,hi-2,hi-3])
                for m in probes:
                    if m<lo or m>hi: continue
                    if (m-s)%2:
                        assert rank_count(a,m)-rank_count(a,m-1)==s+1
                    else:
                        assert critical(a,m,s)[3]<=g
                    counters["contiguous_band_samples"]+=1
        if a in [49,57,65,67,101,129,201,501,1001,10001,100001]:
            examples.append(dict(a=a,T=t,old_cap=Gold,new_cap=G,
                old_one_parity_start=M(a,Gold),new_one_parity_start=start,
                old_both_parity_start=M(a,G3+2),covered_parity=s%2,
                first_contiguous_band_end=ceildiv(C-(a-2)*(G-2),2*(G-2))-1))
    output=dict(status="PASS",counters=counters,examples=examples,
        geometry_scope="The symbolic universal detector theorem is an input; these are exact arithmetic controls, not extrapolation.",
        proofs={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [
            HERE/"SQRT_TAIL_AND_BORDER_BANDS.md",
            HERE.parent/"geometry"/"SQRT_SURPLUS_UNIVERSAL_DETECTORS.md"]})
    (HERE/"SQRT_TAIL_CHECKS.json").write_text(json.dumps(output,indent=2)+"\n")
    print(json.dumps(output,indent=2))

if __name__=="__main__":
    main()

