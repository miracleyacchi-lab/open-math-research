"""Exhaustive superset for i>=3 and transfer product ab<=M."""
from math import gcd,isqrt
import sys
M=int(sys.argv[1]) if len(sys.argv)>1 else 201
assert M>=3

def K(p,i):
    a,b=0,1
    for _ in range(1,i):a,b=b,(p-2)*b-a+1
    return 2*b-1

def N(p,i):
    k=K(p,i);return p*k*(k+1)
rows=qs=divisible=balanced=transfer=hits=0
for p in range(5,M+2):
    i=3
    while (k:=K(p,i))<p*M:
        rows+=1;n=p*k*(k+1)
        for q in range(4,p):
            if N(q,i+1)>n:break
            qs+=1
            if n%q:continue
            divisible+=1
            z=isqrt(1+4*(n//q));l=(z-1)//2
            if l<=k or l%2==0 or l*(l+1)!=n//q:continue
            balanced+=1
            D=gcd(k,l);u,v=k//D,l//D;a=u//gcd(u,q);b=v//gcd(v,p)
            if a*b>M:continue
            transfer+=1
            r,s=0,1;j=1
            while 2*s-1<l:r,s=s,(q-2)*s-r+1;j+=1
            if 2*s-1==l:
                hits+=1;print('COLLISION',p,i,q,j,n)
        i+=1
print(dict(M=M,rows=rows,q_candidates=qs,divisible=divisible,balanced=balanced,transfer=transfer,hits=hits))
assert hits==0
