#!/usr/bin/env python3
"""Exact necessary residue language for one-leaf five-source packets.
No primality claims about Q, and no claim that passing yields an exact forest.
"""
from functools import lru_cache
from fractions import Fraction
from math import isqrt, comb
import json

@lru_cache(None)
def count(k,w,suffix):
    # Count crossing words with multiplicity: good blocks, optionally ONE bad last block.
    # Each block (h,t), h>=1,t>=0, good iff h+t odd. Total h<k, total t<=w.
    # Terminal residue -1 (the crossing block itself is not counted).
    assert k>=1 and w>=0
    ans=1
    for h in range(1,k):
        for t in range(w+1):
            if (h+t)%2: ans+=count(k-h,w-t,suffix)
            elif suffix: ans+=1
    return ans

@lru_cache(None)
def accepts(k,w,suffix,p):
    assert 0<p<1<<k and p%2
    if p==(1<<k)-1:return True
    h=((p+1)&-(p+1)).bit_length()-1
    assert 1<=h<k
    mod=1<<(k-h);u=(p+1)>>h
    for t in range(w+1):
        child=u*pow(5,-t,mod)%mod
        if (h+t)%2:
            if accepts(k-h,w-t,suffix,child):return True
        elif suffix and child==mod-1:return True
    return False

def Qmod(b,q,k):
    B=5**b;modulus=(B+1)*(1<<k)
    num=(pow(B,q,modulus)+1)%modulus
    assert num%(B+1)==0
    return num//(B+1)

def primes(n):
    p=bytearray(b'\1')*(n+1);p[:2]=b'\0\0'
    for v in range(2,isqrt(n)+1):
        if p[v]:p[v*v:n+1:v]=b'\0'*((n-v*v)//v+1)
    return [i for i in range(3,n+1,2) if p[i]]

def fib(n):
    a,b=0,1
    for _ in range(n):a,b=b,a+b
    return a

def main():
    z=Fraction(23,40);y=Fraction(1,5)
    G=z*(1+z*y)/((1-z*z)*(1-y*y));E=z*(z+y)/((1-z*z)*(1-y*y))
    assert G==Fraction(25645,25704) and E==Fraction(17825,25704)
    assert G<1 and 5*20**12<23**12
    S={False:1/(1-G),True:(1+E)/(1-G)}
    dp=[]
    for m in (8,13,16,26,39,52,65,78,104,130):
        for b in (1,2,4):
            k=m+b.bit_length();suffix=b!=1
            for w in sorted({0,1,m//12}):
                N=count(k,w,suffix);weighted=S[suffix]*z**(-(k-1))*y**(-w)
                fixed=(1+int(suffix))*fib(k+1)*comb(k+w,w)
                assert N<=weighted and N<=fixed
                if w==0:assert N==(fib(k+2)-1 if suffix else fib(k+1))
                dp.append({'m':m,'b':b,'k':k,'w':w,'suffix':suffix,'crossing_words':N,'word_bound_capped_at_odd_exponents':min(N,2**(m-1))})
    finite=[];pp=primes(65535)
    for m in (10,13,16):
        for b in (1,2,4):
            k=m+b.bit_length();suffix=b!=1
            for w in (0,1,2,4):
                for scope in ('L5=2','any_prime_packet') if b==1 else ('L5=2',):
                    qmin=max(41//b+int(41%b!=0) if scope=='L5=2' else 5,k+3*w+4)
                    qs=[q for q in pp if q<2**m and q>=qmin and (b!=1 or scope!='L5=2' or q%6==1)]
                    passed=[q for q in qs if accepts(k,w,suffix,Qmod(b,q,k))]
                    assert len({Qmod(b,q,k) for q in qs})==len(qs)
                    finite.append({'m':m,'b':b,'k':k,'w':w,'scope':scope,'q_min':qmin,'q_count':len(qs),'passing':len(passed),'first_passing':passed[:12]})
    return {'G':str(G),'E':str(E),'S':{str(k):str(v) for k,v in S.items()},'dp':dp,'finite':finite,'interpretation':'Necessary residue test only, not primality of Q or actual solutions. Each row has its own q_min. Odd e all packets have no 3; even e at most one bad last complete block.'}

if __name__=='__main__':print(json.dumps(main(),indent=2,sort_keys=True))
