#!/usr/bin/env python3
"""Independent 0/1 subset reachability by charge-indexed integer bitsets.
Small leaves enumerated by an Eratosthenes sieve; logarithms by bit lifting;
real intervals checked by integer cross multiplication, not Fraction DFS.
"""
from fractions import Fraction as F
from math import isqrt
import json
B,K,R,XMAX=26,20,2**24,51
MOD=1<<B; N=MOD//4; MASK=(1<<N)-1
FORBID={79,157,313}

def log(p):
    x=(p if p%4==1 else -p)%MOD
    j=0
    # 5^(2^i)=1+2^(i+2) mod 2^(i+3)
    for i in range(B-2):
        m=1<<(i+3)
        if pow(5,j,m)!=x%m:j+=1<<i
        assert pow(5,j,m)==x%m
    assert pow(5,j,MOD)==x
    return j

def keep(n):
    t=n-1; z=(t&-t).bit_length()-1; d=t>>z
    for b in (37,31,29,23,19,17,13,11,7,5,3,2):
        if b>=n:continue
        u=pow(b,d,n)
        if u==1:continue
        good=False
        for i in range(z):
            if u==n-1:good=True;break
            u=u*u%n
        if not good:return False
    return True

def rot(x,j):
    if not j:return x
    return ((x<<j)&MASK)|(x>>(N-j))

def main():
    sieve=bytearray(b'\x01')*(R+1);sieve[:2]=b'\x00\x00'
    for p in range(2,isqrt(R)+1):
        if sieve[p]:sieve[p*p::p]=b'\x00'*((R-p*p)//p+1)
    assert all(not sieve[2**h-1] for h in range(21,25))
    low=[];high=[]
    for w in range(XMAX+1):
        for h in range(1,B):
            p=(5**w<<h)-1
            if p<=5 or p in FORBID or (h+w)%2==0:continue
            if p<=R:
                if sieve[p]:low.append((p,h,w,log(p)))
            elif keep(p):high.append((p,h,w,log(p)))
    low.sort(); high.sort()
    # Reach[c] contains exactly the residues at total high-leaf cost c.
    reach=[0]*(XMAX+1);reach[0]=1
    for p,h,w,j in high:
        for c in range(XMAX,w-1,-1):
            reach[c]|=rot(reach[c-w],j)
    # Allow root charge W and any unused budget (for h>=B leaves).
    for c in range(1,XMAX+1):reach[c]|=reach[c-1]|rot(reach[c-1],1)
    # Convert to byte arrays for cheap bit queries; exact bitset representation.
    reach=[v.to_bytes(N//8,'little') for v in reach]
    # Precompute products of all suffixes for independent cross multiplication.
    a=[1]*(len(low)+1);b=a.copy()
    for i in range(len(low)-1,-1,-1):
        p=low[i][0];a[i]=a[i+1]*(p+1);b[i]=b[i+1]*p
    rows=[]
    for X in range(1,XMAX+1):
        t=F(5**X,1<<((5**X).bit_length()-1));
        sx=F(5,1<<B)+sum((F(2,p+1) for p,h,w,j in high if w<=X),F(0))
        L=t*(1-sx)*(1-sum((F(1,i) for i in range(1,X+1)),F(0))/2**(K+2))/(1+F(1,2**(2*K)))
        count=hit=nodes=0
        stack=[(0,4,3,0,log(3))]
        while stack:
            i,u,v,c,j=stack.pop();nodes+=1
            if c>X or u*t.denominator>=v*t.numerator or u*a[i]*L.denominator<v*b[i]*L.numerator:continue
            if i==len(low):
                count+=1;z=(-j)%N
                hit+=(reach[X-c][z//8]>>(z%8))&1
                continue
            p,h,w,s=low[i]
            stack.append((i+1,u*(p+1),v*p,c+w,(j+s)%N));stack.append((i+1,u,v,c,j))
        rows.append({'X':X,'nodes':nodes,'real_candidates':count,'joint_candidates':hit})
    primary=json.load(open('verification.json'))
    assert [list(r) for r in low]==primary['low'] and len(high)==primary['high_count']
    for r,s in zip(rows,primary['results']):
        assert all(r[k]==s[k] for k in r), (r,s)
    assert not any(r['joint_candidates'] for r in rows)
    print(json.dumps({'status':'ALL_51_STAR_FRONTIER_CLASSES_EXCLUDED','low_count':len(low),'high_count':len(high),'rows':rows},indent=2))
if __name__=='__main__':main()
