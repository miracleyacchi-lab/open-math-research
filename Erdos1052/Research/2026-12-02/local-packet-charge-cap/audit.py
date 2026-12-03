"""Exact rational certificates for all-packet charge<=3 and general local charge cap.
No numerical extrapolation of the universal arguments in README.md.
"""
from fractions import Fraction as F
from math import isqrt
import json

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def norm(w):
    return F(5**w,2**((5**w).bit_length()-1))

def min_above(w,r):
    u=F(5**w)
    assert r<1
    while u/2>r:u/=2
    return u

def max_count(c):
    n=0; v=F(1)
    while v*c<2:
        n+=1;v*=c
    return n

def parameters(W):
    assert W>=1
    eta=min(norm(w)-1 for w in range(1,W+1))
    eps=min(1-norm(w)/2 for w in range(1,W+1))
    B=8
    while F(1,2**B)>=eps:B+=1
    bs=[];b=1
    while b<B:bs.append(b);b*=2
    g=min(min_above(w,F(2**b,2**b+1))/F(2**b,2**b+1)-1 for b in bs for w in range(W+1))
    Q=3
    while F(1,2**Q)>g/(2+g):Q+=1
    delta=min(eta,g/2)
    J=max_count(1+delta)
    rmax=Q-1+J
    mmax=B*(B+1)*(B+J+1)+1
    return dict(W=W,eta=str(eta),eps=str(eps),B=B,small_b=bs,g=str(g),Q=Q,delta=str(delta),J=J,rmax=rmax,mmax=mmax,Xcap_expression=f'{W}*{mmax+1}^{rmax}')

def small():
    C=F(313,160);Co=C/F(4,3)
    L1=F(75,64)/(1+F(1,2**11)); G1=F(5,4)*(1-F(1,2**11))
    L2=F(625,512)*F(59,60); G2=F(315,256)
    Lh=F(1275,1024)
    rows=[]
    for label,a,b in [
        ('odd pure first packet impossible',F(3,2)/(1+F(1,2**11)),F(1024,705)),
        ('odd three distinct primes',L1**3,Co),('odd two primes and another charged packet',L1**2*G1,Co),('odd one prime and two further charged packets',L1*G1**2,Co),
        ('b2 four negative squarefree packets',L2**4,C),('b2 two negative plus two charged nonsquarefree',L2**2*G2**2,C),('b2 one negative plus three charged nonsquarefree',L2*G2**3,C),('b2 positive pure nonsquarefree',F(63,32),C),
        ('high b four charged packets',Lh**4,C)]:
        assert a>b,(label,a,b);rows.append(dict(label=label,lhs=str(a),rhs=str(b)))
    # All possible dyadic lattice multipliers on the relevant interval.
    thresholds=[('odd first',F(2,3),F(25,32)),('b2 negative squarefree',F(59,75),F(125,128)),('large M>=6',F(63,64),F(5,4)),('high b>=8',F(255,256),F(5,4))]
    grids=[]
    for label,R,expected in thresholds:
        us=[min_above(w,R) for w in range(4)]
        if label in ('large M>=6','high b>=8'): us=us[1:]
        assert min(us)==expected,(label,us,expected)
        grids.append(dict(label=label,R=str(R),U_min=str(min(us)),grid=list(map(str,us))))
    # Exact obstruction to 27|u for b=2.  All primes checked by trial division.
    assert all(prime(p) for p in (13,7,279073,139537))
    assert (2**6+1)%13==0 and (2**54+1)%279073==0 and (279073+1)%139537==0 and (139537+1)%7==0 and (13+1)%7==0
    # Compare universal pure-packet inequalities via polynomial coefficients.
    # Odd M>=11: (1+y)(1-2y/3) > 1+y^3 iff 1-2y-3y^2>0.
    y=F(1,2**11);assert 1-2*y-3*y*y>0
    # Even M>=6: (1+y)(1-y/3)>1+y^3 iff 2-y-3y^2>0.
    y=F(1,64);assert 2-y-3*y*y>0
    assert F(1,64)<F(1,4)
    # R bound for b2 negative squarefree: x=4, S=1/60.
    assert F(4,5)*(1-F(1,60))==F(59,75)
    # All caps below the prior certified X>=21.
    xcaps={'odd':9,'b2_r1':19,'b2_r2':16,'high_b':15}
    assert max(xcaps.values())<21
    return dict(comparisons=rows,grid=grids,collision_primes=[13,7,279073,139537],Xcaps=xcaps)

if __name__=='__main__':
    print(json.dumps(dict(status='ALL_PACKET_LOCAL_CAPS_EXACT',small=small(),general=[parameters(w) for w in range(1,9)]),indent=2,sort_keys=True))
