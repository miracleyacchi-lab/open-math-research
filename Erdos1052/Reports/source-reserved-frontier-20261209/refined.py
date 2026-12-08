"""Refine every high-path start by finite doubling lookahead + infinite tail."""
from fractions import Fraction as F
from functools import lru_cache
from math import prod
import base as c
import check_joint as j
import json
@lru_cache(None)
def path(p,d=6):
    if not d:return F(p+1,p-1)
    v=F(4*p,4*p-1) # jump m>=8, with unconditional continuation bound
    q=2*p-1
    if c.prime(q):v=max(v,path(q,d-1))
    return F(p+1,p)*v

def independent_path(p,d=6):
    pref=F(1);best=F(1)
    for _ in range(d):
        pref*=F(p+1,p)
        best=max(best,pref*F(4*p,4*p-1))
        p=2*p-1
        if not c.prime(p):return best
    return max(best,pref*F(p+1,p-1))
@lru_cache(None)
def weight(J,m,odd):
    B=2**m;U=16*B;P=prod(J);b=max(U+1,2*P-1)
    cap=F(b+1,b-1)
    for p in c.smooth(B,U,P):
        if c.valid(p,odd) and c.prime(p):cap=max(cap,path(p))
    return cap
@lru_cache(None)
def leaf_tail(m,odd):
    B=2**m;U=4096*B
    z=sum((path(p)-1 for p in c.smooth(B,U) if c.valid(p,odd) and c.prime(p)),F(0))
    W=0
    while 5**(W+1)<=U:W+=1
    z+=F(8*(W+1),U)+F(5,5**(W+1))
    assert z<1
    return z

def main():
    controls=0
    for p in range(7,10000,6):
        if c.prime(p):
            for d in (1,3,6):
                assert path(p,d)==independent_path(p,d)<=F(p+1,p-1)
                controls+=1
    basic_weight=c.weight;basic_tail=c.leaf_tail
    for m in (8,10,12):
        assert leaf_tail(m,True)<=basic_tail(m,True)
        for J in [(7,),(19,),(31,),(7,19),(19,31,127)]:assert weight(J,m,True)<=basic_weight(J,m,True)
    c.weight=weight;c.leaf_tail=leaf_tail;j.reserved_cap.cache_clear()
    P2,res2=j.run_prefix(2,(10,12));P4,res4=j.run_prefix(4,(10,12))
    result={'status':'PASS_OPEN_H2','doubling_controls':controls,'e2':res2,'e4':res4,'e4_colour_analysis':j.analyse(P4,12)}
    print(json.dumps(result,indent=2,sort_keys=True))
if __name__=='__main__':main()
