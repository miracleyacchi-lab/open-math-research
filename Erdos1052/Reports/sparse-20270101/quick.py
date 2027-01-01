"""Check collisions with both sides even. Requires the extensions script."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'extensions-20270101'))
from extensions import factors,divisors
from math import gcd

def pp(n):
    if n<2:return False
    if n%2==0:return n&(n-1)==0
    if pow(2,n-1,n)!=1:
        # A composite prime power must be an exact kth power for some k>=2.
        for k in range(2,n.bit_length()+1):
            a,b=1,1<<((n.bit_length()+k-1)//k)
            while a+1<b:
                h=(a+b)//2
                if h**k<=n:a=h
                else:b=h
            if a**k==n:return pp(a)
        return False
    return len(factors(n))==1
def even(a):
    t=2**a
    for Z in divisors(t+1):
        if Z==1:continue
        for d in range(1,a+1):
            L=2**d
            # w=t, Q=L, either z=Z or P=Z
            w=t
            y=L*w
            c=(w+1)//Z
            x,r=divmod(y+1,L*(c+1)-1)
            if not r and 1<x<min(w,Z) and max(w,Z)<y and gcd(x,w*Z)==1 and pp(Z) and pp(x):
                yield x,y,w,Z
            if Z<L:
                x,r=divmod(L*(Z-1)*(w+1),Z*(L-1))
                x-=1
                if not r and 1<x<w and x%2 and gcd(x,Z)>1 and pp(Z*x):
                    yield x,y,w,Z*x
            # x=t, P=L, Q=Z
            if L<Z:
                w,r=divmod(L*(Z-1)*(t+1),Z*(L-1))
                w-=1
                if not r and w>t and w%2 and gcd(w,Z)>1 and pp(w*Z):
                    yield t,w*Z,w,t*L
if __name__=='__main__':
    rows=[]
    for a in range(1,97):
        print('checking',a,flush=True)
        for x,y,w,z in even(a):
            assert x<min(w,z) and max(w,z)<y
            assert (x+1)*(y+1)*w*z==(w+1)*(z+1)*x*y
            rows.append((x,y,w,z))
            print(a,x,y,w,z,flush=True)
    print('total',len(rows))
