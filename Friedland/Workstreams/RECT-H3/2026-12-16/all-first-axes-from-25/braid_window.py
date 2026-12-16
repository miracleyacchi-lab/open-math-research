#!/usr/bin/env python3
"""Interval verification of sufficient braid inequalities, not a rank sampler."""
from collections import Counter
from hashlib import sha256
from math import isqrt
assert __debug__

def ceil(x,y):
    return (x+y-1)//y

def gate(a,b,lo,hi):
    L=a+b-2
    low=ceil(a*b*(L+lo),2*L+lo)
    high=ceil(a*b*(L+hi),2*L+hi)
    m=low//a
    M=ceil(high,a)
    k,K=b-m,b-M
    d,D=2*low//a-b,ceil(2*high,a)-b
    cap=min(d+1,K-D-1)
    if d<1 or m<k or cap<2:
        return
    copies,res=divmod(D+1,cap*(cap-1))
    last=0 if not res else (isqrt(4*res-3)+3)//2
    assert last==0 or 2<=last<=cap
    assert copies*cap*(cap-1)+last*(last-1)>=D+1
    W=copies*cap+last
    T=W+(W+2*b+a+hi)//d
    p=m-T-2
    v=ceil(M+T-2*W,K)
    park=p>=k+3 and (W+1)*(K-D-1)>=M+T-W+D+1
    if park:
        v=0
    if (a-3)*m+W+2<T*(k-d)+k*(2+v):
        return
    ell=a-2+lo-D-T-2-v
    if p>=k+3:
        method='full'
    elif p>=D+1 and ell>=M-W-1:
        method='separate'
    elif p>=D+4 and (p-3)*ell>=p*(D+1):
        method='embedded'
    else:
        return
    return (method,int(park),cap,copies,last,T,v)

def main():
    log=sha256()
    pairs=boxes=triples=0
    count=Counter()
    for a in range(25,48):
        for b in range(4*a,400*a):
            L=a+b-2
            cut=(isqrt((a+3)**2+8*(a-7)*L)-a-3)//2
            assert cut*(cut+a+3)<=2*(a-7)*L<(cut+1)*(cut+a+4)
            first=1+max(cut,b//3 if b<150*a else 12*b//25)
            assert 5<=first<=b and L+b<(a-1)*(b-1)
            pairs+=1
            stack=[(first,b)]
            cursor=first
            while stack:
                lo,hi=stack.pop()
                assert lo==cursor and lo<=hi<=b
                result=gate(a,b,lo,hi)
                if not result:
                    assert lo<hi,(a,b,lo,hi)
                    mid=(lo+hi)//2
                    stack.extend(((mid+1,hi),(lo,mid)))
                    continue
                cursor=hi+1
                boxes+=1
                triples+=hi-lo+1
                count[result[:2]]+=1
                log.update((','.join(map(str,(a,b,lo,hi)+result))+'\n').encode('ascii'))
            assert cursor==b+1
    print('pairs',pairs,'intervals',boxes,'braid triples',triples)
    print('interval counts (core method,park)',sorted(count.items()))
    print('SHA256 ordered interval records',log.hexdigest())

if __name__=='__main__':
    main()
