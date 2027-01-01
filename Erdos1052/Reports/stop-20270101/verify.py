"""Finite search with at most J maximal prime powers outside a single chain."""
from math import isqrt, gcd
from functools import lru_cache
from collections import Counter
import sys
@lru_cache(50000)
def base(x):
    for p in range(2,isqrt(x)+1):
        if x%p==0:
            while x%p==0:x//=p
            return p if x==1 else 0
    return x
def solve(J):
    hits=set()
    hist=Counter()
    def dfs(a,b,last,tip,j,height):
        hist[height]+=1
        if a>=2*b:
            if a==2*b:hits.add(b)
            return
        if j==0 and b%2:return
        if j==0:
            x=last+1
            if x>2 and x%2 and a*(x+1)==2*b*x and gcd(b,x)==1 and base(x)==x and (not tip or (x+1)%(2*tip)==0):hits.add(b*x)
            return
        upper=1+(2*b*(j+2))//(2*b-a)
        # With one exception left, only two exceptional values need separate tests.
        step=2*tip if tip and j<=1 else 1
        lo=last+1
        lo+=(-1-lo)%step
        choices=range(lo,upper+1,step)
        if j==1:
            from itertools import chain
            choices=chain(choices,[k*a//(2*b-a) for k in (1,2)
                if k*a%(2*b-a)==0 and k*a//(2*b-a)>last and k*a//(2*b-a) not in choices])
        for x in choices:
            if j==1 and tip and x*(2*b-a) not in (a,2*a) and x>2*tip and (x+1)%(2*tip):continue
            if gcd(b,x)>1:continue
            p=base(x)
            if not p:continue
            if j and (j!=1 or x*(2*b-a) in (a,2*a)) and (p==2 or j>1 or b%2==0):
                dfs(a*(x+1),b*x,x,tip,j-1,height+1)
            if x==p and p>2 and (not tip or (x+1)%(2*tip)==0):
                dfs(a*(x+1),b*x,x,x,j,height+1)
    dfs(1,1,1,0,J,0)
    print(J,sum(hist.values()),max(hist),sorted(hits),flush=True)
if __name__=='__main__':
    for j in range(int(sys.argv[1])+1):solve(j)
