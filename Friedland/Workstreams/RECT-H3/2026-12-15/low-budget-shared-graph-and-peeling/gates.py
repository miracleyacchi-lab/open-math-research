from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction as F
from math import gcd
# States L satisfying C=c numerator/t, b=L+2-a.
# Linear inequalities in integer L, then congruence.
def ceildiv(a,b):return -((-a)//b)
def states(t,a,d,n):
    g=t*(t-1)-d; A=a-t; B=-a*(a-2)+g+n
    lo=max(2*a-2,d+2*t+1);hi=None
    # p L+q>=0
    inequalities=[(A-t,B+t*(a-3)),(t*(a-1)-A,t*((a-1)*(1-a)-1)-B),
       (A*g-t*n,B*g), ((t+A)-(A*g-t*n),B-B*g-t)]
    for p,q in inequalities:
        if p>0:lo=max(lo,ceildiv(-q,p))
        elif p<0:hi=min(hi,q//(-p)) if hi is not None else q//(-p)
        elif q<0:return None
    if hi is not None and hi<lo:return None
    v=gcd(A,t)
    if B%v:return None
    mod=t//v
    res=0 if mod==1 else (-B//v*pow(A//v,-1,mod))%mod
    lo+= (res-lo)%mod
    if hi is not None:
        hi-=(hi-res)%mod
        if hi<lo:return None
    return lo,hi,mod,A,B
def at(S,L,t):return (S[3]*L+S[4])//t
# exact affine minimum check with function integer at progression
def positive(S,f):
    lo,hi,step,_,_=S
    z=f(lo)
    if z<0:return False
    if hi is not None:return f(hi)>=0
    return f(lo+step)>=z
