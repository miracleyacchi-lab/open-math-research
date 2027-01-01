from functools import lru_cache
from math import isqrt
@lru_cache(None)
def prime(n):
    return all(n%i for i in range(3,min(2000,isqrt(n)+1),2))
def run(d):
    H=(3**d).bit_length()
    counts=[0]*(H+1)
    def go(last,u,h,b,D):
        counts[h]+=1
        if D<=0:return
        if b>=97 and D==1 and h==(1+b%2):raise ValueError((d,h,b))
        if h<=1:return
        M=h+(h*3**b)//D
        if M<=last:return
        if M>=3**max(97,b):raise ValueError("core")
        # Next ordinary p contributes at most jmax
        jmax=0
        while 2*3**(jmax+1)<=M+1:jmax+=1
        top=b+jmax
        for l in range(h-1,1,-1):
            if top>=97:break
            top=2*top+l.bit_length()
        if top<97:return
        ds=[1]
        for v in u:ds += [w*v for w in ds if w*v<=(M+1)//2]
        for v in ds:
            for i in range(1,h):
                z=v<<i
                j=0
                while z<=M+1:
                    p=z-1
                    if p>last and prime(p):
                        delta=D*3**j-(D+3**b)//(v<<i)
                        go(p,[w for w in u if v%w]+[p],h-i,b+j,delta)
                    z*=3;j+=1
    go(3,[],H,d,2**H-3**d)
    print(d,sum(counts),flush=True)
for d in range(1,15):run(d)
