#!/usr/bin/env python3
"""Independent leaf enumeration and charge-indexed reachability verification."""
from fractions import Fraction as F
from math import isqrt
import json
from pathlib import Path
B=26; R=1<<24; XMAX=100; M=32
N=1<<(B-2); MASK=(1<<N)-1; MOD=1<<B

def log5(p):
    x=(p if p%4==1 else -p)%MOD
    j=0;v=1
    for i in range(B-2):
        if ((x-v)>>(i+2))&1:
            j|=1<<i;v=v*pow(5,1<<i,MOD)%MOD
    assert v==x and pow(5,j,MOD)==x
    return j

def keep(p):
    t=p-1;s=(t&-t).bit_length()-1;d=t>>s
    for b in (37,31,29,23,19,17,13,11,7,5,3,2):
        if b>=p:continue
        z=pow(b,d,p)
        if z==1:continue
        good=False
        for i in range(s):
            if z==p-1:good=True;break
            z=z*z%p
        if not good:return False
    return True

def rot(x,j):
    return x if j==0 else ((x<<j)&MASK)|(x>>(N-j))

def main():
    primary=json.loads(Path(__file__).with_name('verification.json').read_text())
    sieve=bytearray(b'\1')*(R+1);sieve[:2]=b'\0\0'
    for p in range(2,isqrt(R)+1):
        if sieve[p]:sieve[p*p::p]=b'\0'*((R-p*p)//p+1)
    # Independently sum all smooth labels > R by a finite rectangle plus exact tails.
    W=0
    while 2*5**W<=R+1:W+=1
    S=F(5,2*5**W)
    for w in range(W):
        h=1
        while 2**h*5**w<=R+1:h+=1
        S+=F(4,2**h*5**w)
    result={'status':'PASS','cases':{}}
    for parity,forbid in [(2,{7,13}),(4,{79,157,313})]:
        low=[];high=[];reject=0
        for w in range(XMAX+1):
            for h in range(1,B):
                p=(5**w<<h)-1
                if p<=5 or p in forbid or (h+w)%2==0:continue
                if not (sieve[p] if p<=R else keep(p)):
                    reject+=1;continue
                (low if p<=R else high).append((p,h,w,log5(p)))
        low.sort();high.sort()
        orig=primary['cases'][str(parity)]
        assert (len(low),len(high),reject)==(orig['optional_low'],orig['high_retained'],orig['rejects'])
        # Every high candidate can be used once. Descending costs enforce 0/1 use.
        reach=[0]*(XMAX+1);reach[0]=1
        for p,h,w,j in high:
            for c in range(XMAX,w-1,-1):reach[c]|=rot(reach[c-w],j)
        # Allow any unused charge and any center charge W, each unit adding residue 1.
        for c in range(1,XMAX+1):reach[c]|=reach[c-1]|rot(reach[c-1],1)
        reach=[v.to_bytes(N//8,'little') for v in reach]
        # Recursive rational interval test, unlike the primary integer stack.
        suffix=[F(1)]*(len(low)+1)
        for i in range(len(low)-1,-1,-1):
            p=low[i][0];suffix[i]=suffix[i+1]*F(p+1,p)
        eps=F(len(low)+1,1<<(M+1));rows=[]
        for X in range(1,XMAX+1):
            z=5**X;T=F(z,1<<(z.bit_length()-1))
            sx=min(S,F(5,1<<B)+sum((F(2,p+1) for p,h,w,j in high if w<=X),F(0)))
            L=T*(1-sx)*(1-eps)/(1+F(1,1<<(2*M)))
            nodes=real=joint=0
            def dfs(i,f,c,j):
                nonlocal nodes,real,joint
                nodes+=1
                if c>X or f>=T or f*suffix[i]<L:return
                if i==len(low):
                    real+=1;k=(-j)%N
                    joint+=(reach[X-c][k//8]>>(k%8))&1
                    return
                p,h,w,s=low[i]
                dfs(i+1,f,c,j);dfs(i+1,f*F(p+1,p),c+w,(j+s)%N)
            dfs(0,F(4,3),0,log5(3))
            ref=orig['rows'][X-1]
            assert (nodes,real,joint)==(ref['nodes'],ref['real'],ref['joint']), (parity,X)
            rows.append({'X':X,'nodes':nodes,'real':real,'joint':joint})
        result['cases'][str(parity)]={'optional_low':len(low),'high_retained':len(high),'rejects':reject,'rows':rows}
        del reach
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
