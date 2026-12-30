"""Bounds for ordered odd chain lengths. Pure Python, no floating point."""
from math import gcd, isqrt
from functools import lru_cache
from bisect import bisect_right
import sys
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def primitive_primes(limit):
    """Smallest prime factor sieve, and the order criterion for 2."""
    from array import array
    spf = array('I', [0]) * (limit+1)
    for i in range(2, isqrt(limit)+1):
        if spf[i]: continue
        for j in range(i*i, limit+1, i):
            if not spf[j]: spf[j]=i
    for p in range(3, limit+1, 2):
        if spf[p] or p % 8 not in (3, 5): continue
        n=p-1
        while n>1:
            r=spf[n] or n
            if pow(2,(p-1)//r,p)==1: break
            while n%r==0: n//=r
        else:
            yield p

def prime_powers(n):
    """Each odd prime power -> its base, otherwise zero or one."""
    from array import array
    a=array('I',[0])*(n+1)
    for p in range(3,n+1,2):
        if a[p]:continue
        if p*p<=n:
            for u in range(p*p,n+1,2*p):a[u]=1
        m=p
        while m<=n:
            a[m]=p
            m*=p
    return a

def clog(n):
    assert n>=1
    return (n-1).bit_length()

def fracbits(a,b):
    """ceil(log2(a/b)), for a>=b>0."""
    return clog((a+b-1)//b)

class Primes:
    def __init__(self,limit):
        self.limit=limit
        self.it=primitive_primes(limit)
        self.mass=[]
        self.data=[]
        self.M=1
    def cover(self,bits):
        # Return L,R,H forcing x-1 >= M > 2**bits when length >= L.
        while not self.mass or self.mass[-1]<=bits:
            p=next(self.it,None)
            if p is None: raise ValueError("increase prime limit",bits,self.limit)
            self.M*=p
            h=self.M.bit_length()
            j=1
            while 1<<(j+1)<(p+1)*(h+j+2):j+=1
            self.mass.append(h)
            self.data.append((p+j-1,p,h))
        return self.data[bisect_right(self.mass,bits)]
    def tail(self,bits):
        # Tail includes the even component. Bound is < 2**(-bits).
        b=bits+1
        while True:
            L,R,H=self.cover(b)
            if L>=bits+3 and H>=bits+2+clog(H+2**22+2*R):
                return L,R,H
            b=H

def solve(s,pr,cut,cap,depth):
    """A solution with at least s+1 odd chains has its (s+1)st shortest < L."""
    pp=prime_powers(cap)
    nodes=[0]*(s+1)
    coarse=[0]*(s+1)
    assert cap>=cut>1
    ymax=[0]*(cut+1)
    for x in range(1,cut+1):
        ymax[x]=ymax[x-1]
        t=x
        while t<=cap and pp[t]>1:
            ymax[x]=max(ymax[x],t)
            t=2*t-1
        if x>=3 and x%2:assert t<=cap
    @lru_cache(None)
    def rough(h,u,m):
        # D <= 2**h, 1/(1 - N/(2D)) <= 2**u.
        if m==0:return u
        t=u+fracbits(128*m,63)
        if t < cut.bit_length() and (1<<t) < cut:
            h1=h+clog(ymax[1+(1<<t)])
            return max(u,rough(h1,h1+1,m-1))
        # If N*(x+1) > 2*D*(x-1), then y < N*(x+1).
        h1=2*h+t+2
        worst=max(u,rough(h1,h1+1,m-1))
        if m==1:
            # Equality at infinity is impossible at length >=4 by v_3.
            return max(worst,t+3,h+t+1)
        ell=pr.cover(t)[0]-1
        # Equality at infinity gives R' = 2*(y-1)/y.
        worst=max(worst,rough(t+ell,t+ell,m-1))
        # If the limit is strictly below 2, the gap is already visible.
        return max(worst,rough(h+t+ell,h+t+1,m-1))
    record=[1]
    def walk(N,D,m,start,used,prior):
        nodes[m]+=1
        assert 0<N<2*D and gcd(N,D)==1
        u=fracbits(2*D,2*D-N)
        if m==0:return u
        xmax=1+256*m*D//(63*(2*D-N))
        if xmax<start:return u
        h=clog(D)
        if xmax>cut or (m<=depth and s>depth+1) or rough(h,u,m)<=record[0]:
            coarse[m]+=1
            return rough(clog(D),u,m)
        ans=u
        for x in range(start,xmax+1,2):
            if pp[x]<2 or used%pp[x]==0 or (x+1)//2 in prior:continue
            t=x
            a=x+1
            bases=used
            while a*N<2*t*D:
                if t>cap:
                    coarse[m]+=1
                    return max(ans,rough(clog(D),u,m))
                p=pp[t]
                if p<2 or bases%p==0:break
                bases*=p
                b=a*N
                d=t*D
                z=gcd(b,d)
                ans=max(ans,go(b//z,d//z,m-1,x+2,bases,prior+(t,)))
                t=2*t-1
                a*=2
        return ans
    def go(*args):
        ans=walk(*args)
        record[0]=max(record[0],ans)
        return ans
    U=go(1,1,s,3,1,())
    L,R,H=pr.tail(U+6)
    return U,L,R,H,nodes,coarse

if __name__=="__main__":
    s,cut,cap,limit,depth=map(int,sys.argv[1:])
    pr=Primes(limit)
    for j in range(s+1):
        print(j,solve(j,pr,cut,cap,depth),flush=True)
