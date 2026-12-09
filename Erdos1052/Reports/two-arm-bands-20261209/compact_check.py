from fractions import Fraction as F
from math import isqrt
from itertools import product
def prime(n):
    return n>=2 and (n==2 or (n%2 and all(n%d for d in range(3,isqrt(n)+1,2))))
def path_gap(T):
    lim=1+4//(T-1)
    delta=(T-1)/2; nodes=0
    stack=[(s,F(s+1,s)) for s in range(3,lim+1,2) if prime(s) and F(s+1,s)<T]
    while stack:
        p,f=stack.pop(); nodes+=1
        gap=T-f; delta=min(delta,gap/2); hi=1+4*f//gap
        for m in range(2,(hi+1)//p+1,2):
            q=m*p-1
            if prime(q):
                ff=f*F(q+1,q)
                if ff<T: stack.append((q,ff))
    return delta,nodes
def core_gap(B,T):
    ps=[p for p in range(3,B+1,2) if p!=5 and prime(p)]
    out=[]; total=0
    for flags in product((0,1),repeat=len(ps)):
        f=F(1)
        for p,z in zip(ps,flags):
            if z:f*=F(p+1,p)
        if f<T:
            d,n=path_gap(T/f);out.append(f*d);total+=n
    return min(out),len(out),total
for B in (3,7,11):
    delta,c,n=core_gap(B,F(2))
    a=e=1;m=2
    while F(2,2**a)>=delta/4:a+=1
    while F(2,5**e)>=delta/4:e+=1
    while 2**m<=B or F(12*m*m+28*m+32,2**m)>=delta/4:m+=1
    print(B,str(delta),c,n,a,e,m,2**m)
