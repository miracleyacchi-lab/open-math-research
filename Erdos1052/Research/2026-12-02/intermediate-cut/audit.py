"""Exact determinant certificate for the intermediate-cut transfer gap.
No finite exponent-search assumption. See README for Matveev and forest proofs.
"""
from fractions import Fraction as F
from math import gcd, isqrt
import json

def log_interval(n, terms=350):
    z=F(n-1,n+1); z2=z*z; p=z; s=F(0)
    for j in range(terms):
        s+=2*p/(2*j+1); p*=z2
    return s,s+2*p/((2*terms+1)*(1-z2))
L2,U2=log_interval(2); L5,U5=log_interval(5)
LO,HI=L5/U2,U5/L2
assert F(1,2)<L2<U2<1 and 1<L5<U5<2 and 2<LO<HI<3
assert 336*30**5<5*2**31

def gap(N):
    x=(LO+HI)/2
    p0,p1,q0,q1=0,1,1,0
    while True:
        k=x.numerator//x.denominator
        p0,p1=p1,k*p1+p0; q0,q1=q1,k*q1+q0
        E=max(abs(q1*LO-p1),abs(q1*HI-p1))
        if q1>N and N*E<1:
            assert gcd(p1,q1)==1
            return p1,q1,(1-N*E)/q1
        x-=k
        assert x
        x=1/x

def max_m(g):
    # g is a positive lower bound on |lambda-1|/3.
    lo=0; hi=1
    while g*2**hi<1: hi*=2
    while hi-lo>1:
        m=(hi+lo)//2
        if g*2**m<1:lo=m
        else:hi=m
    return lo

# Matveev proves m<2**40 whenever w<=m**3 and |lambda-1|<3*2^-m.
U=2**40; steps=[]
while U>=28:
    N=U**3; p,q,g=gap(N)
    # exp derivative on the interval between 0 and ln(lambda) is >=1/2;
    # ln(2)>1/2, so |lambda-1| >= |w*alpha-z|/4.
    V=min(U,max_m(g/12))
    assert V<U
    steps.append(dict(U=U,N=N,p=p,q=q,new_U=V))
    U=V
assert U<28

# Independent exact arithmetic controls for the prior equal-X rigidity proof.
# These are not finite searches for H2 solutions.
for M in range(1,129):
    y=F(1,2**M)
    assert 1+y>(1+y**3)**2
    if M%2==1 and M>=3:
        assert (1+y)*(1-2*y/3)>1+y**3
    if M%2==0 and M>=6:
        assert (1+y)*(1-y/3)>1+y**3
        assert (1+y)*(1-F(5,8)*y)*(1-y/3)>1+y**3

# q=3, b=2: two extra q-powers give 27|u, impossible by a duplicate 7.
def prime(n): return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
assert all(prime(p) for p in (7,13,139537,279073))
assert pow(2,54,13)==12 and pow(2,54,279073)==279072
assert 279073+1==2*139537 and (139537+1)%7==0 and (13+1)%7==0

# Check the residue proof, for all k mod 4 and odd-prime classes mod 15.
# q=3 and q=5 need separate representatives because divisibility is exact.
residue_cases=0
for k in range(3,7):
    for q in [3,5,7,11,13,17,19,23,29,31]:
        for j in range(2,6):
            def excluded(i):
                M3=pow(2,k,3)*pow(q,i-1,3)%3
                M5=pow(2,k,5)*pow(q,i-1,5)%5
                return M3==2 or M5 in (1,4)
            assert excluded(j) or excluded(j+1)
            residue_cases+=1

# Elementary near-unity inequalities for truncated nested solutions.
# Work with exact fractions; c,f may be any integers >=a,e here.
near_unity=0
for a in (1,2,6,14,28,48,100):
    for e in (1,2,4,41,43,100):
        u,v=F(1,2**a),F(1,5**e); m=min(a,e)
        for c in (a,a+1,3*a,9*a):
            r=(1+F(1,2**c))/(1+u)
            assert F(1,2)<r<=1 and r*(1+u)*(1+v)<2
            assert 1-r<3*F(1,2**m) and r*(1+u)*(1+v)-1<3*F(1,2**m)
            near_unity+=1
        for f in (e,e+1,3*e,9*e):
            r=(1+F(1,5**f))/(1+v)
            assert F(1,2)<r<=1 and r*(1+u)*(1+v)<2
            assert 1-r<3*F(1,2**m) and r*(1+u)*(1+v)-1<3*F(1,2**m)
            near_unity+=1
print(json.dumps(dict(status='INTERMEDIATE_CUT_GAP_CERTIFICATE',matveev_initial_cap=2**40,final_cap=U,steps=steps,pure_ratio_controls=128,prime_witnesses=4,residue_controls=residue_cases,near_unity_controls=near_unity),indent=2))
