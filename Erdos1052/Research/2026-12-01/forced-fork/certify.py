#!/usr/bin/env python3
"""Generate exact polynomial certificates, using SymPy solely for algebra."""
import json
from math import lcm
from sympy import symbols, Rational, prod, cancel, fraction, Poly, expand
x=symbols('x'); y=symbols('y'); base=1024
L=1+1/x-1/(x*x*(x-1))
U=(1+1/x)/(1-1/(x*(x*x-1)))
p1=4*x-3; q1=32*x-7; q3=64*x-15; q4=128*x-31; ell3=128*x-1
r=128*p1-1
U1=4*x/p1*(r+1)/r*(1+1/(7*(r-1)))
branch=2*(2*x-1)*p1/(2*(2*x-1)*p1-2)
U2=32*x/q1*(8*q1)/(8*q1-2)
U3=64*x/q3*(8*q3)/(8*q3-2)
expressions={
 'forbid_small_parent':4*x/p1*32*x/q1*(32*x-24)/(32*x-25)-U,
 'branch_bound':(r+1)/r*(1+1/(7*(r-1)))-branch,
 'force_64':L-U1*U2/(1-Rational(5,252)/x),
 'force_fork':L-U1*U3/(1-Rational(17,4032)/x),
 'fork_exclusive':4*x/p1*128*x/q4*(ell3+1)/ell3-U,
}
result={}
for name,expr in expressions.items():
    n,d=fraction(cancel(expr))
    a=[int(z) for z in reversed(Poly(n,x).all_coeffs())]
    b=[int(z) for z in reversed(Poly(d,x).all_coeffs())]
    shifted=lambda p:[int(z) for z in reversed(Poly(expand(p.subs(x,y+base)),y).all_coeffs())]
    an,bn=shifted(n),shifted(d)
    assert min(an)>0 and min(bn)>0
    result[name]={'num':a,'den':b,'shift_num':an,'shift_den':bn}
# New local obstructions, valid on all c in these progressions (c>=53 suffices).
# r=61: q3 divisible; r=29: both fork candidates composite.
# Check all classes in a complete period by ordinary modular exponentiation.
examples=[]
for p,period,offset in [(61,30,11),(29,1218,11),(53,156,29)]:
    # For p=53 period 156 multiple of ord_53(4)=26 and 6.
    assert pow(4,period,p)==1 and period%6==0
    assert offset%6==5
    xx=pow(4,offset,p)
    if p in (61,53):
        assert (64*xx-15)%p==0
        kind='forced_64_composite'
    else:
        assert period%p==0 and (128*xx-31)%p==0 and (2*offset+7)%p==0
        kind='both_fork_candidates_composite'
    examples.append({'prime':p,'period':period,'offset':offset,'kind':kind})
print(json.dumps({'base':base,'inequalities':result,'progressions':examples},indent=2,sort_keys=True))
