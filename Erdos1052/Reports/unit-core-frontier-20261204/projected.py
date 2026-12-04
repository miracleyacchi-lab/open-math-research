#!/usr/bin/env python3
"""Independent bitset verification of the seven dyadic precision bounds.
Uses the actual frontier result as claimed values, not as trusted reachability.
"""
import json
from fractions import Fraction as F
from math import isqrt
B,K,R,XMAX=26,20,2**24,51
MOD=1<<B;N=MOD//4;FORBID={79,157,313}

def log5(p):
    x=(p if p%4==1 else -p)%MOD;y=1;j=0
    for i in range(B-2):
        m=1<<(i+3)
        if y%m!=x%m:j+=1<<i;y=y*pow(5,1<<i,MOD)%MOD
        assert y%m==x%m
    assert y==x
    return j

def keep(n):
    s=((n-1)&-(n-1)).bit_length()-1;d=(n-1)>>s
    for b in (37,31,29,23,19,17,13,11,7,5,3,2):
        if b>=n:continue
        u=pow(b,d,n)
        if u==1:continue
        for i in range(s):
            if u==n-1:break
            u=u*u%n
        else:return False
    return True

def main():
    expected=json.load(open('frontier.json'))
    sieve=bytearray(b'\x01')*(R+1);sieve[:2]=b'\x00\x00'
    for p in range(2,isqrt(R)+1):
        if sieve[p]:sieve[p*p::p]=b'\x00'*((R-p*p)//p+1)
    low=[];high=[]
    for w in range(XMAX+1):
        for h in range(1,B):
            p=(5**w<<h)-1
            if p<=5 or p in FORBID or (h+w)%2==0:continue
            if p<=R:
                if sieve[p]:low.append((p,h,w,log5(p)))
            elif keep(p):high.append((p,h,w,log5(p)))
    low.sort();high.sort();assert len(low)==expected['low_count'] and len(high)==expected['high_count']
    a=[1]*(len(low)+1);b=a.copy()
    for i in range(len(low)-1,-1,-1):
        p=low[i][0];a[i]=a[i+1]*(p+1);b[i]=b[i+1]*p
    rows=[]
    for row in expected['rows']:
        X=row['X'];v=row['max_log_v2'];size=1<<(v+1) if v is not None else 2
        mask=(1<<size)-1
        def rot(x,j):
            j%=size
            return x if j==0 else ((x<<j)&mask)|(x>>(size-j))
        reach=[0]*(X+1);reach[0]=1
        for p,h,w,j in high:
            for c in range(X,w-1,-1):reach[c]|=rot(reach[c-w],j)
        for c in range(1,X+1):reach[c]|=reach[c-1]|rot(reach[c-1],1)
        T=F(5**X,1<<((5**X).bit_length()-1));S=F(5,1<<B)+sum((F(2,p+1) for p,h,w,j in high if w<=X),F(0))
        L=T*(1-S)*(1-sum((F(1,i) for i in range(1,X+1)),F(0))/2**(K+2))/(1+F(1,2**(2*K)))
        count=upper=lower=nodes=0;stack=[(0,4,3,0,log5(3)%size)]
        while stack:
            i,u,v0,c,j=stack.pop();nodes+=1
            if c>X or u*T.denominator>=v0*T.numerator or u*a[i]*L.denominator<v0*b[i]*L.numerator:continue
            if i==len(low):
                count+=1;r=(-j)%size;A=reach[X-c]
                upper+=(A>>r)&1
                if v is not None:
                    r%=size//2;lower+=bool(((A>>r)|(A>>(r+size//2)))&1)
                continue
            p,h,w,s=low[i];stack.append((i+1,u*(p+1),v0*p,c+w,(j+s)%size));stack.append((i+1,u,v0,c,j))
        assert nodes==row['nodes'] and count==row['real_candidates'] and upper==0
        if count:assert lower>0
        rows.append({'X':X,'nodes':nodes,'real_candidates':count,'max_log_v2':v,'too_divisible_candidates':upper,'at_max_candidates':lower})
    return {'status':'PASS','rows':rows,'scope':'Independent exact projected bitset verification; maximum possible valuation in the relaxed class only.'}
if __name__=='__main__':print(json.dumps(main(),indent=2))
