"""Exact 2-adic decoding certificate. No search over a,e or H2 solutions."""
import json
from itertools import combinations
from math import isqrt

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def lucas_lehmer(h):
    if h==2:return True
    if not prime(h):return False
    M=(1<<h)-1;s=4
    for _ in range(h-2):s=(s*s-2)%M
    return s==0

def log5(x,B):
    """Unique 0<=j<2^(B-2) with 5^j=x mod 2^B, by bit lifting."""
    M=1<<B;x%=M
    assert x%4==1
    j=0;y=1
    for i in range(B-2):
        mod=1<<(i+3)
        if (y-x)%mod:
            j+=1<<i;y=y*pow(5,1<<i,M)%M
        assert (y-x)%mod==0
    assert pow(5,j,M)==x
    return j

def log5_independent(x,B):
    # Recover low exponent bit, divide by 5, then use squares of base.
    M=1<<B;z=x%M;j=0;b=5
    for i in range(B-2):
        if z%(1<<(i+3))!=1:
            j|=1<<i;z=z*pow(b,-1,M)%M
        assert z%(1<<(i+3))==1
        b=b*b%M
    assert z==1
    return j

def decode(x,B):
    """Recover subset of {2,...,B-1} from product of 1-2^h mod 2^B."""
    M=1<<B;v=1;S=[]
    assert x%4==1
    for h in range(2,B):
        if (v-x)%(1<<(h+1)):
            S.append(h);v=v*(1-(1<<h))%M
        assert (v-x)%(1<<(h+1))==0
    return S

def verify(B):
    M=1<<B;N=1<<(B-2)
    hs=[h for h in range(2,B) if lucas_lehmer(h)]
    logs={h:log5((1-(1<<h))%M,B) for h in hs}
    assert logs=={h:log5_independent((1-(1<<h))%M,B) for h in hs}
    out=[];seen=set()
    for mask in range(1<<len(hs)):
        S=[h for i,h in enumerate(hs) if (mask>>i)&1]
        x=1
        for h in S:x=x*(1-(1<<h))%M
        assert x not in seen;seen.add(x)
        assert decode(x,B)==S
        w=(-sum(logs[h] for h in S))%N
        assert (pow(5,w,M)*x)%M==1
        assert w==log5_independent(pow(x,-1,M),B)
        out.append((w,S,x))
    all_nonempty=min((r for r in out if r[1]),key=lambda r:r[0])
    three=min((r for r in out if 2 in r[1]),key=lambda r:r[0])
    return {'B':B,'k_min':B-1,'allowed_h':hs,'subsets':len(out),'mandatory_3_subsets':len(out)//2,
            'min_nonempty':{'w':all_nonempty[0],'h':all_nonempty[1]},
            'min_with_3':{'w':three[0],'h':three[1]}}

if __name__=='__main__':
    print(json.dumps([verify(B) for B in (24,32,40,48,56,64,72,80,96,112,128,160,192,256)],sort_keys=True,indent=2))
