#!/usr/bin/env python3
"""Independent recurrence for the exact-grid numerical layer bounds."""
from fractions import Fraction as Q
import json, sys


def floor_strict(x):
    a,b=x.numerator,x.denominator
    return (a-1)//b


def grid(pb,db,limit):
    # Iterate the exact fractional normalization, without exponent search.
    v=Q(1)
    for w in range(1,limit+1):
        v*=pb
        while v>=db: v/=db
        while v<1: v*=db
        assert 1<v<db
        yield w,v,v/db


def layer_check(N,x,pb,db,cap,m,limit):
    e=g=m*N; best_up=None; best_down=None; last=m-1
    for w,u,d in grid(pb,db,limit):
        if w<m: continue
        B=pb**w
        if x>=2*(B+1):
            t=floor_strict(2*B*(cap-1)); e+=max(0,N-t)
        best_up=u if best_up is None or u<best_up else best_up
        best_down=d if best_down is None or d>best_down else best_down
        if best_down>=1-Q(1,x): continue
        f=best_up*(1-Q(1,x))
        if f<=1: continue
        t=floor_strict((cap-1)/(f-1)); gain=max(0,N-t); g+=gain
        if gain: last=w
    return dict(elementary=e,exact_grid=g,best=max(e,g),last_nonzero_layer=last)


def check_pp(q,m,limit):
    # Eligible exponents of c=q^j: all j>=1 if q=1 mod3,
    # only even j otherwise. Count via arithmetic progressions.
    step=1 if q%3==1 else 2
    N=(m-1)//step
    def eligible(xneed):
        j=step; c=q**step
        while 4**c<xneed:
            j+=step; c*=q**step
        return max(0,(m-1)//step-j//step+1)
    e=g=1+N; best_up=None; best_down=None
    for w,u,d in grid(5,2,limit):
        B=5**w
        e+=max(0,eligible(2*(B+1))-(B-1))
        best_up=u if best_up is None or u<best_up else best_up
        best_down=d if best_down is None or d>best_down else best_down
        # Instead of deriving an integer x_need, count the eligible j
        # by directly checking the two exact rational inequalities.
        j=step; c=q**step
        while True:
            x=4**c
            if best_down<1-Q(1,x) and best_up*(1-Q(1,x))>=1+(best_up-1)/2:break
            j+=step;c*=q**step
        E=max(0,(m-1)//step-j//step+1)
        t=floor_strict(1/(best_up-1))
        g+=max(0,E-t)
        if t>=N and B>N:break
    return dict(elementary=e,exact_grid=g,best=max(e,g))


if __name__=='__main__':
    data=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'result.json'))
    for row in data['squarefree_pair_bounds']:
        N=row['groups'];q=row['q_min']
        assert row['binary']==layer_check(N,4**q,5,2,Q(3,2),1,1024),row
        assert row['five']==layer_check(N,5**q,2,5,Q(2),2,1024),row
        assert row['transfer_X_from_five']==3*(row['five']['best']-1)//7+1
    for row in data['prime_power_bounds']:
        assert row['bound']==check_pp(row['q'],row['m'],1024),row
    print('INDEPENDENT_LAYER_BOUNDS_ACCEPTED',len(data['squarefree_pair_bounds'])*2,len(data['prime_power_bounds']))
