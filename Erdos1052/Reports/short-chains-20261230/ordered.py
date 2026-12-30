"""Smallest chain lengths via truncated supply at primes of low order. Integer arithmetic."""
from math import gcd,prod,isqrt
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
if not __debug__:raise RuntimeError("enable assertions")
root=Path(__file__).parent
Q=10**18
def vp(a,p):
    v=0
    while a%p==0:a//=p;v+=1
    return v
def order(p):
    z=2
    for k in range(1,p):
        if z==1:return k
        z=z*2%p
    assert False
@lru_cache(None)
def base(x):
    assert x>1 and x%2
    for p in range(3,min(1000,isqrt(x))+1,2):
        if x%p==0:
            while x%p==0:x//=p
            return p if x==1 else 0
    if x<10**6:return x
    # A possible prime or prime power with no factor below 1000.
    if all(pow(a,x-1,x)==1 for a in (2,3,5)):return x
    for e in range(2,1+x.bit_length()//9):
        lo=1;hi=1<<((x.bit_length()+e-1)//e)
        while hi-lo>1:
            t=(lo+hi)//2
            if t**e<=x:lo=t
            else:hi=t
        if lo**e==x:return x
    return 0
def try_bound(i,k,num,limit=5000000,cap=1500000):
    # To fail the bound, at most i-1 chains can have length <k and at
    # least one long chain must be present. All cutoffs return "unknown".
    orderp=[(p,order(p)) for p in range(3,201,2) if all(p%j for j in range(2,isqrt(p)+1)) and order(p)<k]
    assert len(orderp)>0
    nodes=pruned=0
    def conflicts(N,D):
        # For all p in orderp we know v_p(Y)=v_p(D)-v_p(N).
        # At most one value of v2(a) can occur.
        pos=None
        avoid=set()
        for p,d in orderp:
            v=vp(D,p)-vp(N,p)
            if v<0:return True
            if v==0:
                if not d&(d-1) and d%2==0:avoid.add(vp(d,2)-1)
                continue
            if d%2:return True
            h=vp(d,2)-1
            if pos is not None and h!=pos:return True
            pos=h
            if v<vp(2**(d//2)+1,p):return True
        return pos in avoid
    def go(N,D,h,start,path,used):
        nonlocal nodes,pruned
        nodes+=1
        m=i-1-len(path)
        must=[]
        for p,d in orderp:
            v=vp(N,p)-vp(D,p)
            if v<=0:continue
            if used%p==0:pruned+=1;return None
            must.append((p,d,v))
        if len(must)>m:pruned+=1;return None
        # H = N/D. Future h includes k for each unchosen long chain.
        lower=h+k-1
        # g <= log(2/H). For more precision use its first 4 terms.
        g=2*D-N
        V=2*D
        f=g*(12*V**3+g*(6*V**2+g*(4*V+3*g)))
        den=12*V**4
        # f/den <= log(2/H) <= num/Q + 2^-lower + 2m/(x-1)
        a=Q*(1<<lower)
        w=f*a-den*(num*(1<<lower)+Q)
        if w<=0:
            if m==0 and conflicts(N,D):pruned+=1;return None
            return 'overlap',path
        if not m:return None
        xmax=1+2*m*den*a//w
        if nodes>cap:return 'cutoff',path,xmax
        if len(must)==m:
            targets=set()
            for p,d,v in must:
                y=p**v
                while y<=(xmax<<min(k,d)):
                    for a1 in range(min(k,d)):
                        if (y-1)%(2<<a1):break
                        x=1+((y-1)>>a1)
                        if start<=x<=xmax:targets.add(x)
                    y*=p
            choices=sorted(targets)
        elif m==1:
            # For a given length the gap g' is increasing in x.
            T=Q*(1<<lower)
            E=num*(1<<lower)+Q
            choices=set()
            for q in (1<<a for a in range(k-1)):
                # 0 < (2D-N) q (x-1) + 2D - 2Nq <= (E/T) 2D (1+q(x-1))
                t=min(xmax,1+(T*(2*N*q-2*D)+E*2*D)//(q*(T*g-2*D*E))) if T*g>2*D*E else xmax
                lo=max(start,2+(2*N*q-2*D)//(q*g))
                if t-lo>limit:return 'last cutoff',path,lo,t
                choices.update(range(lo+(lo%2==0),t+1,2))
            choices=sorted(choices)
        else:
            if xmax>limit:return 'cutoff',path,xmax
            choices=range(start,xmax+1,2)
        for x in choices:
            if any(2*y-1==x for z,y in path):continue
            t=x;v=x+1;U=used
            for ell in range(1,k):
                if N*v>=2*D*t:break
                p=base(t)
                if not p or gcd(t,U)!=1:break
                U*=t
                if m==1 and conflicts(N*v,D*t):
                    pruned+=1
                else:
                    c=gcd(N*v,D*t)
                    nxt=go(N*v//c,D*t//c,h+vp(x+1,2)+ell-1,x+2,path+((x,t),),U)
                    if nxt:return nxt
                t=t*2-1;v*=2
        return None
    failure=go(1,1,0,3,(),1)
    return failure,nodes,pruned
def data():
    d={}
    for line in (root/'tail.log').read_text().splitlines():
        k,m,pp,a,b,c,s=map(int,line.split())
        assert s==pp+a+b+c
        d[k]=s
    d[40]=22968*1000
    d[60]=8311
    return d
if __name__=='__main__':
    j=1
    for k,n in data().items():
        if k==3:continue
        while j<=7:
            fails,num,pr=try_bound(j,k,n)
            print(j,k,n,num,pr,'unknown' if fails else 'proved',fails or '',flush=True)
            if fails:break
            j+=1

    assert j==8
