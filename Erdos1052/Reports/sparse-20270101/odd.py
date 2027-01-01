"""Complete each odd pair under a finite cap on the common even exponent."""
import sys
from pathlib import Path
from math import gcd
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'general-cut-20270101'))
from search import solve,sigma
for x,y,w,z in [(9,125,25,13),(449,78125,3125,521)]:
    for a in range(1,41):
        core=(2**a)*x*y
        ans,nodes=solve(core)
        valid=[]
        for n in ans:
            g=n//(x*y)
            if gcd(g,w*z)==1:
                assert sigma(n)==2*n and sigma(g*w*z)==2*g*w*z
                valid.append((n,g*w*z))
        print(x,a,nodes,valid,flush=True)
