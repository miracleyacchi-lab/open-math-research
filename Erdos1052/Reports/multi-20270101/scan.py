"""Python 3. Check r growing ordinary prime chains with J exceptional blocks."""
from math import gcd,isqrt
from functools import lru_cache
from collections import Counter
@lru_cache(maxsize=100000)
def base(x):
    for p in range(2,isqrt(x)+1):
        if x%p==0:
            while x%p==0:x//=p
            return p if x==1 else 0
    return x
def solve(r,J,L):
    hist=Counter()
    answers=set()
    def dfs(a,b,tips,last,j,depth):
        hist[depth]+=1
        if a>=2*b:
            if a==2*b:answers.add(b)
            return
        if not j and b%2:return
        upper=1+2*b*(2*r+j)//(2*b-a)
        if not j:upper=min(upper,last+1)
        for x in range(last+1,upper+1):
            if gcd(x,b)!=1:continue
            exc=j and (j>1 or x*(2*b-a) in (a,2*a))
            if not exc and (x%2==0 or min(tips)**L>x):continue
            p=base(x)
            if not p:continue
            if exc and (b%2==0 or p==2 or j>1):
                dfs(a*(x+1),b*x,tips,x,j-1,depth+1)
            if p==x and p>2:
                for i,q in enumerate(tips):
                    if i and q==tips[i-1]:continue
                    if q and ((x+1)%(2*q) or x<q**L):continue
                    nxt=tuple(sorted(tips[:i]+tips[i+1:]+(p,)))
                    dfs(a*(x+1),b*x,nxt,x,j,depth+1)
    dfs(1,1,(0,)*r,1,J,0)
    print(r,J,L,sum(hist.values()),max(hist),sorted(answers),flush=True)
if __name__=='__main__':
    for r,L in [(2,3),(3,7),(4,16)]:
        for J in (1,2):
            solve(r,J,L)
