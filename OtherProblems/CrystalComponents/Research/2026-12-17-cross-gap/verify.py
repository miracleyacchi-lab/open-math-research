"""Complete bounded-cross-gap exclusion. Only exact integer operations."""
from math import gcd
import argparse

def components(p,i):
    a,b=0,1
    for _ in range(i):
        a,b=b,(p-2)*b-a+2
    return 2*a-1,2*b-1

def upper_index(w):
    i=3
    while 2**(i-1)<2*(10*i+1)**2*w**4:
        i+=1
    return i-1

def scan(W):
    stats=dict(gaps=0, index_cases=0, first_rows=0, divisible_pairs=0, ordered_cross_pairs=0, hits=0)
    for w in range(2,W+1,2):
        stats['gaps']+=1
        for i in range(2,upper_index(w)+1):
            stats['index_cases']+=1
            c=2*(10*i+1)**2*w**4
            cap=max(w*(w+1)*(w+2),(10*i+4)*w*w)
            xs=[x for x in range(1,5*i*w,2) if gcd(x,w)==1]
            for p in range(5,cap):
                if (p-3)**(i-1)>=c:
                    break
                a,b=components(p,i)
                N=a*b+1
                S=a+b
                assert N%S==0
                k=N//S
                if k>=c:
                    break
                stats['first_rows']+=1
                for x in xs:
                    X=x+w
                    if a%x or b%X:
                        continue
                    M=w*(x+X)
                    if k>=2*M*M or p*x>=M*X:
                        continue
                    stats['divisible_pairs']+=1
                    y,Y=a//x,b//X
                    if y>=Y:
                        continue
                    if any(gcd(z,zp)>1 for h,z in enumerate((x,X,y,Y)) for zp in (x,X,y,Y)[h+1:]):
                        continue
                    c1,d1=sorted((x*Y,X*y))
                    if c1<=a or d1>=b:
                        continue
                    stats['ordered_cross_pairs']+=1
                    s=c1+d1; denom=(c1+1)*(d1+1)
                    if s*s%denom==0:
                        q=s*s//denom
                        if 4<=q<p:
                            stats['hits']+=1
                            print('COLLISION',dict(p=p,i=i,q=q,w=w,x=x,y=y,X=X,Y=Y,n=a*b))
        if w%10==0:
            print('completed',w,stats,flush=True)
    print('RESULT',dict(max_gap=W,**stats),flush=True)
    return stats

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-gap',type=int,default=20);args=ap.parse_args();scan(args.max_gap)
