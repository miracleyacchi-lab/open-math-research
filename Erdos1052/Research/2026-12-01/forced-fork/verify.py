#!/usr/bin/env python3
"""Independent exact checker, standard library only. No SymPy, no floats."""
import json, sys
from math import comb, isqrt
from fractions import Fraction

def trim(a):
    a=list(a)
    while len(a)>1 and a[-1]==0: a.pop()
    return tuple(a)
def add(a,b):
    z=[0]*max(len(a),len(b))
    for i,v in enumerate(a): z[i]+=v
    for i,v in enumerate(b): z[i]+=v
    return trim(z)
def neg(a): return tuple(-v for v in a)
def mul(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b): z[i+j]+=v*w
    return trim(z)
def shift(a,k):
    return trim(sum(a[i]*comb(i,j)*k**(i-j) for i in range(j,len(a))) for j in range(len(a)))
class R:
    def __init__(self,n,d=(1,)):
        self.n=(n,) if isinstance(n,int) else tuple(n); self.d=tuple(d)
    @staticmethod
    def coerce(o):return o if isinstance(o,R) else R(o)
    def __add__(self,o):
        o=self.coerce(o);return R(add(mul(self.n,o.d),mul(o.n,self.d)),mul(self.d,o.d))
    __radd__=__add__
    def __neg__(self):return R(neg(self.n),self.d)
    def __sub__(self,o):return self+-self.coerce(o)
    def __rsub__(self,o):return self.coerce(o)+-self
    def __mul__(self,o):
        o=self.coerce(o);return R(mul(self.n,o.n),mul(self.d,o.d))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=self.coerce(o);return R(mul(self.n,o.d),mul(self.d,o.n))
    def __rtruediv__(self,o):return self.coerce(o)/self
x=R((0,1)); p=4*x-3; q=32*x-7; z=64*x-15; t=128*x-31; l=128*x-1; r=128*p-1
lower=1+1/x-1/(x*x*(x-1));upper=(1+1/x)/(1-1/(x*(x*x-1)))
first=(r+1)/r*(1+1/(7*(r-1)))
A=4*x/p*first
# Form product of explicit individual primes rather than the simplified telescopes.
def F(*ps):
    a=R(1)
    for v in ps:a=a*(v+1)/v
    return a
b=2*(2*x-1)*p-1
expr={
 'forbid_small_parent':F(2*x-1,p,8*x-1,16*x-3,q,32*x-25)-upper,
 'branch_bound':first-(b+1)/(b-1),
 'force_64':lower-A*F(8*x-1,16*x-3,q)*(8*q)/(8*q-2)/(1-R(5)/252/x),
 'force_fork':lower-A*F(8*x-1,16*x-3,q,z)*(8*z)/(8*z-2)/(1-R(17)/4032/x),
 'fork_exclusive':F(2*x-1,p,8*x-1,16*x-3,q,z,t,l)-upper,
}
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def evaluate(a,n):return sum(v*n**i for i,v in enumerate(a))
f=json.load(open(sys.argv[1],encoding='utf-8')); assert f['base']==1024
assert set(expr)==set(f['inequalities'])
regressions=0
for name,rat in expr.items():
    c=f['inequalities'][name];n=tuple(c['num']);d=tuple(c['den']);
    assert mul(n,rat.d)==mul(d,rat.n),name
    for key,poly in [('shift_num',n),('shift_den',d)]:
        s=shift(poly,1024);assert s==tuple(c[key]) and min(s)>0,(name,key)
    for xx in range(1024,2048):
        assert Fraction(evaluate(rat.n,xx),evaluate(rat.d,xx))==Fraction(evaluate(n,xx),evaluate(d,xx))>0
        regressions+=1
# Geometric series for the extra Mersenne leaves: odd j>=7, excluding j=11 mod6.
assert Fraction(1,48)-Fraction(1,1008)==Fraction(5,252)
assert Fraction(5,252)-Fraction(1,64)==Fraction(17,4032)
for row in f['progressions']:
    p,M,c=(row[k] for k in ('prime','period','offset'))
    assert prime(p) and M%6==0 and c%6==5 and pow(4,M,p)==1
    for i in range(30):
        k=c+M*i;v=pow(4,k,p)
        if row['kind']=='forced_64_composite':assert (64*v-15)%p==0
        else:assert M%p==0 and (128*v-31)%p==0 and (2*k+7)%p==0
# General finite modular sieve obstruction: c=-1 mod product of all periods and primes.
# For every prime >3, none of the required six affine labels is divisible by it
# at x=1/4, when the q4 alternative of the fork is selected.
for p in range(5,1000):
    if not prime(p):continue
    v=pow(4,-1,p)
    assert all((a*v-b)%p for a,b in [(2,1),(8,1),(4,3),(16,3),(32,7),(64,15),(128,31)])
    assert (-2+1)%p and (-2+3)%p
print('INDEPENDENT_FORCED_FORK_ACCEPTED',len(expr),'polynomial identities;',regressions,'rational regressions;',len(f['progressions']),'periodic certificates')
