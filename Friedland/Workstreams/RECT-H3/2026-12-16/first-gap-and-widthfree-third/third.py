"""Exact E<=3b bounded-width gate and replay manifest. No external modules.
Usage: python3 -B third.py > third.tsv
Columns: a b E c_lo c_hi c_test method k M_or_t.
For method=rank the last tested c needs an actual witness.
"""
from collections import Counter
from math import gcd
import sys
def ceil(n,d):return -((-n)//d)

def record(a,b,E,k):
    f=E-(a+b-2)
    if k<a:
        for M in range(k,b):
            B=b-M
            h=1+ceil(f,B)
            if h-1>k:break
            q=1+f//B
            if (k-q)*(h-1)>a-1:continue
            cap=k*(a-k)//(h-1)+(M-k)*(a-k+(a-1)//(h-1))
            if a*M-(a+M-2)-k<=cap:
                return "marked",M
    B=b-k
    for t in range(a+k-1):
        h=ceil(E-t,B)
        if h<2:continue
        p=max(k,h+(h-1)*max(0,k-h),t-k+1)
        T=B//h
        if T<k:continue
        if p<a and (a-p)*T>=(a-1)*k-t and p*k-k>=t:
            return "higher",t
        if (k,h) in ((5,3),(6,3)):
            p=max(k+1,t-k+1)
            if p<a and (a-p)*T>=(a-1)*k-t and p*k-k>=t:
                return "fivecore" if k==5 else "poles",t
    return None

def scalar(a,b,E,c,k):
    L=a+b-2
    f=E-L
    D=c-L
    den=L*f*D
    C1=E*E*D
    C=max(C1,E*f*D+c*L*L,L*f*D+f*f*c+L*L*D)
    small=C
    if f>=L and (b-1)*(k+1)>=E:
        small=min(C,max(C1,(E+L)*f*D+L*L*f))
    if k*den<small:return False
    if E>2*(L-1):
        big=C
        if f>=L and f*D*L-L**3>=(a+k-3)*(f*f-L*L):
            big=C1
        if k*den*(b-2*k+2)<big*(b-k+1):return False
    return True

def integer(a,b,E,c,k):
    L=a+b-2
    f=E-L
    D=c-L
    r=a*b-E
    K=ceil(E,b-1)
    cross=max(0,E-2*(L-1))
    for w in range(1,L):
        low=max(1,ceil((r-E-D)*w+1,c-w))
        if L-w<=b+1-K:
            low=max(low,ceil((r-E-(L-w))*w+1,D)-w)
        for g in range(low,f+1):
            p=w+g
            cost=k*(L-w)*g
            if L-w>b-k:
                cost-=k*(k-1)*min(g,cross)
            charge=max(0,1+r*w-c*p)
            if cost+charge<=p*(E-p):
                return False
    return True

def classify(a,b,E,lo,hi):
    L=a+b-2
    f=E-L
    r=a*b-E
    if f<=9 or L>=f*f-2*f:return hi,"normal",0,0
    j=1
    while j<a and (j+1)*(L-j)<=E:j+=1
    if E<=j*L:return hi,"positive",0,0
    if r%a==0 or (a%2==0 and 2*r%a==0):return hi,"divisible",0,0
    c=hi
    while c>=lo and c//gcd(r,c)<=4:c-=1
    if c<lo:return 0,"reduced",0,0
    for k in range(min(a,(b+1)//2),2,-1):
        rec=record(a,b,E,k)
        if rec is None:continue
        name,size=rec
        if scalar(a,b,E,lo,k):return c,name+"_scalar",k,size
        if integer(a,b,E,c,k):return c,name+"_integer",k,size
    return c,"rank",0,0

def intervals():
    for a in range(9,65):
        for b in range(a,65):
            L=a+b-2
            for E in range(2*b+1,3*b+1):
                r=a*b-E
                lo=max(L+1,(r-1)*L//(E+1)+1)
                hi=min((a-1)*(b-1)-1,r*L//E)
                if lo<=hi:yield a,b,E,lo,hi
if __name__=="__main__":
    counts=Counter()
    triples=0
    direct=0
    for a,b,E,lo,hi in intervals():
        c,name,k,size=classify(a,b,E,lo,hi)
        print(a,b,E,lo,hi,c,name,k,size)
        counts[name]+=1
        triples+=hi-lo+1
        if name=="rank":direct+=c-lo+1
    print("intervals",sum(counts.values()),"triples",triples,"below-rank-test",direct,"methods",sorted(counts.items()),file=sys.stderr)

