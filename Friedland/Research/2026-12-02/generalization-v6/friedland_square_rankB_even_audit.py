#!/usr/bin/env python3
"""Exact finite-field regressions of the even-n cycle-breaking construction.
The general theorem relies on the symbolic first-order analysis in
FRIEDLAND_SQUARE_THREE_RANK_BANDS_20261202.md, not these tests.
"""
from fractions import Fraction
import argparse,json,time
from test_friedland_even_n import get_factors,fullrank

def cycle_relation_derivative(n,h):
    assert n>=4 and n%2==0 and 0<=h<n//2
    s=0;t=2*h;j=t+1;l=1;theta=n+1
    a=lambda i,u: (u+1)+theta*(i==u)
    b=lambda i,u: (i+1)+theta*(i==u)
    denom=theta+n*(n+1)//2
    vs=[Fraction(1,theta)*(1-Fraction(n*(u+1),denom)) for u in range(n)]
    # beta*vs=(1, ...,1) by the Sherman-Morrison identity
    assert all(sum(b(i,u)*vs[u] for u in range(n))==1 for i in range(n))
    C=[]
    for u in range(n):
        if u==t:
            x=Fraction((a(l,t)-a(l,j))*(b(s,t)-b(l,t)),a(s,t)-a(s,j))
        else:
            x=Fraction((a(l,t)-a(l,u))*(b(s,u)-b(l,u)),a(s,t)-a(s,u))
        C.append(x)
    scalar=sum(v*C[u] for u,v in enumerate(vs))
    return scalar

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--max-n',type=int,default=10);ap.add_argument('--primes',type=int,nargs='+',default=[101,103]);ap.add_argument('--derivative-max-n',type=int,default=44)
    args=ap.parse_args()
    for n in range(4,args.derivative_max_n+1,2):
        vals=[cycle_relation_derivative(n,h) for h in range(n//2)]
        assert all(v!=0 for v in vals)
        print('CYCLE_FIRST_ORDER_RELATION_NONZERO',n,'cycles',len(vals),'all_nonzero',True,flush=True)
    for n in range(4,args.max_n+1,2):
        f,_=get_factors(n,'x',1)
        for p in args.primes:
            started=time.time();rank,rows=fullrank(n,f,p)
            assert rank==rows,(n,p,rank,rows)
            print('ORIGINAL_FULL_TANGENT_GF',p,'n',n,'rows',rows,'rank',rank,'secs',round(time.time()-started,2),flush=True)
    print('ALL_EVEN_N_CYCLE_TESTS_PASSED',flush=True)
if __name__=='__main__':main()
