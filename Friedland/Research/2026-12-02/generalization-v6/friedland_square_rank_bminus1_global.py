#!/usr/bin/env python3
"""Exact GF(p) audit of rank-B-1 block gluing with common first/second factors.
Checks a deterministic random specialization, not the all-n theorem.
"""
import argparse,json,random,time
from test_friedland_even_n import fullrank

def factors(n,seed=20261202,p=101):
    assert n>=3
    rng=random.Random(seed)
    m=n+1;h=n-1;c=n*h;r=n*n-1
    points=[]
    for group in range(h):
        for t in range(m):
            x=[rng.randrange(p) for _ in range(m)]
            y=[rng.randrange(p) for _ in range(m)]
            z=[0]*c
            if t<n:z[group*n+t]=1
            else:
                for u in range(n):z[group*n+u]=1
            points.append((x,y,z))
    assert len(points)==r
    return points

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-n',type=int,default=8);ap.add_argument('--p',type=int,default=101)
    args=ap.parse_args()
    for n in range(3,args.max_n+1):
        tic=time.perf_counter(); attempts=[]
        for attempt in range(12):
            seed=20261202+attempt
            x=factors(n,seed=seed,p=args.p)
            rk,rows=fullrank(n,x,args.p)
            attempts.append({'seed':seed,'rank':rk})
            if rk==rows:break
        assert rk==rows,(n,rk,rows,attempts)
        print(json.dumps({'n':n,'a':n+1,'b':n+1,'c':n*(n-1),'terms':n*n-1,'rows':rows,'rank':rk,'p':args.p,'attempts':attempts,'seconds':round(time.perf_counter()-tic,2)}),flush=True)
    print('RANK_B_MINUS_ONE_GLOBAL_FINITE_REGRESSIONS_PASSED',flush=True)
