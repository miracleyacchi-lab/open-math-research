from fractions import Fraction as F
from math import prod,isqrt,gcd
import json
def prime(n): return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def order(a,m):
    assert gcd(a,m)==1
    x=a%m;k=1
    while x!=1:x=x*a%m;k+=1
    return k
def cover(lo,hi,B,target):
    k=len(lo);d=hi[0]-lo[0];w=d/B
    assert all(y-x==d for x,y in zip(lo,hi))
    assert prod(lo)<=target<=prod(hi)
    botlo=lo[:];bothi=[x+w for x in lo];toplo=[y-w for y in hi];tophi=hi[:]
    prev=None;picked=None;checks=0
    for j in range(k+1):
        a=prod(toplo[:j]+botlo[j:]);b=prod(tophi[:j]+bothi[j:])
        if prev is not None:
            assert a<=prev;checks+=1
        if a<=target<=b and picked is None:picked=j
        prev=b
    assert picked is not None
    j=picked
    return toplo[:j]+botlo[j:],tophi[:j]+bothi[j:],j,checks
cnt=0
for B in (2,3,4,8,16):
    k=2*B+1
    for i in range(1,8):
        d=F(1,100+i);lo=[F(1,2)+F((j*7+i)%37,100) for j in range(k)];hi=[x+d for x in lo]
        a,b=prod(lo),prod(hi)
        for t in (a,(a+b)/2,b):
            _,_,_,c=cover(lo,hi,B,t);cnt+=c
M=15;L=order(2,M);B=2**L;k=2*B+1
hs=[];h=1
while len(hs)<k:
    h+=L
    if prime(h):hs.append(h)
H0=hs[-1]+1+L;delta=F(1,2**(H0-1));hi=[1-F(1,2**h) for h in hs];lo=[x-delta for x in hi]
assert prod(lo)>=F(14,15) and prod(lo)<prod(hi)<1
assert all(hi[i]<lo[i+1] for i in range(k-1))
target=(prod(lo)+prod(hi))/2
last=hs[:];labels=[2**h-1 for h in hs];seen=set(labels);steps=0;overlaps=cnt;selected=0
for level in range(8):
    lo,hi,j,c=cover(lo,hi,B,target);overlaps+=c
    for i in range(j,k):
        selected+=1
        for H in range(H0+level*L,H0+(level+1)*L):
            d=H-last[i];assert d>0 and d%L==1
            p=2**d*labels[i]-1
            assert p not in seen and p%M==1 and p%2==1 and (p+1)%5!=0
            assert (p+1)//2**d==labels[i] and labels[i]%2==1
            assert 2**(H-1)<p<2**H
            seen.add(p);labels[i]=p;last[i]=H;steps+=1
    assert all(F(p,2**h)==y for p,h,y in zip(labels,last,hi))
    assert prod(lo)<=target<=prod(hi)
for X in range(order(5,M//5),81,order(5,M//5)):
    p=2*5**X-1
    assert p%3==1 and p%5==4 and (p+1)//2==5**X and p%4==1
    assert p not in seen
print(json.dumps(dict(modulus=M,order=L,base=B,chains=k,prime_leaf_exponents=hs,block_levels=8,selected_blocks=selected,actual_integer_row_checks=steps,distinct_labels=len(seen),exact_interval_overlap_checks=overlaps,mixed_singleton_controls=40,midpoint_enclosed=True,smooth_target_numeric_search=False),indent=2))
