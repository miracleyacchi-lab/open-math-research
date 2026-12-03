"""Exact continued-fraction bounds for simultaneous odd-divisor extensions.
The universal estimate uses Matveev as explained in README; no H2 solution search.
"""
from fractions import Fraction as F
import json

def log_interval(n, terms=350):
    z=F(n-1,n+1)
    z2=z*z
    p=z
    s=F(0)
    for j in range(terms):
        s+=2*p/(2*j+1)
        p*=z2
    return s,s+2*p/((2*terms+1)*(1-z2))

L2,U2=log_interval(2)
L5,U5=log_interval(5)
LO,HI=L5/U2,U5/L2
assert F(1,2)<L2<U2<1 and 1<L5<U5<2
assert 2<LO<HI<3
assert F(336,5)*30**5 < 2**31

def gap(N):
    # For x<=N, q>N and gcd(p,q)=1, |p*x-q*y|>=1.
    a=(LO+HI)/2
    p0,p1=0,1
    q0,q1=1,0
    while True:
        k=a.numerator//a.denominator
        p0,p1=p1,k*p1+p0
        q0,q1=q1,k*q1+q0
        err=max(abs(q1*LO-p1),abs(q1*HI-p1))
        if q1>N and N*err<1:
            return p1,q1,(1-N*err)/q1
        a-=k
        if not a: raise ValueError('increase log precision')
        a=1/a

def max_exp(g,base):
    # Strict g < base**(-m). g is a proven positive lower bound.
    assert g>0
    lo=0; hi=1
    while g*base**hi<1: hi*=2
    while hi-lo>1:
        m=(hi+lo)//2
        if g*base**m<1: lo=m
        else: hi=m
    return lo

def cap(R,base,minimum):
    assert R>=1
    s=(3*R-1).bit_length()
    U=2**40*(s+1)
    steps=[]
    while U>=minimum:
        N=R*U
        p,q,g=gap(N)
        # If lambda<1, lambda >=1/(1+2**(-minimum)).
        # If lambda>1, exp derivative is >=1.
        if base==2: g*=L2/(1+F(1,2**minimum))
        else: g*=L2
        new=min(U,max_exp(g,base))
        steps.append(dict(U=U,N=N,p=p,q=q,new_U=new))
        if new==U: break
        U=new
    return dict(R=R,base=base,minimum=minimum,cap=U,excluded=U<minimum,steps=steps)

if __name__=='__main__':
    cases=[]
    for R in [3,10,1000,10**6,10**9,10**10,10**11,10**12,10**13,10**15,10**18,10**21,10**24,10**25,10**26,10**27,10**28]:
        cases.extend([cap(R,2,48),cap(R,5,41)])
    print(json.dumps({'status':'EXACT_NESTED_GAP_CERTIFICATES','cases':cases},indent=2))
