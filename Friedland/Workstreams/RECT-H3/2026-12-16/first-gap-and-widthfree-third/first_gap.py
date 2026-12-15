#!/usr/bin/env python3
"""Exact arithmetic cover for c=a+b-1. Run with assertions enabled."""
from collections import Counter
import json,hashlib
from pathlib import Path
assert __debug__
joint={(12,14),(19,20),(20,20)}

def data(a,b):
    m=b//2
    c=a+b-1
    L=c-1
    R=(a*b*c+L+c-1)//(L+c)
    h=R-a*m
    if b%2==0:
        assert 2<=h and 2*h<a
        src=[(m,a+h-3)]*h+[(m+1,h-1)]*h
        tgt=[(m-h,m,a-1)]*(a-2*h)
        hole=0
    else:
        k=a-h
        assert k>=1 and 2*h>a and h>=3
        src=[(m+1,h-2)]*(2*h-a)
        tgt=[(m+k,m+1,a-1)]*k+[(m-h+1,m,a-1)]*k
        hole=k
    return m,h,src,tgt,hole

def transport(a,b):
    m,h,S,T,hole=data(a,b)
    d=len(S)
    n=len(T)
    if not d<=n<=3*d:return False
    if b%2==0:
        u=a+h-3
        if u<2 or (u+1)//2+2>a-1 or h+1>a-1:return False
        label_min=m-a-h-1
        demand_min=m-2*a-3*h+2
        total=n*(m-h)-h*(2*a+4*h-2)
        W,H,s=h,n,2
    else:
        k=a-h
        if d<k or h>a-1:return False
        label_min=m+1-h
        demand_min=min(m+k-2*h+2,m-h+1 if d==k else m-3*h+3)
        total=k*(2*m+k-h+1)-d*(2*h-2)
        W,H,s=d,k,1
    return (label_min>=12 and demand_min>=6 and total>=12*d
            and d+n+H-1<W*(H-s))

def check(a,b,records):
    m,h,S,T,hole=data(a,b)
    used=[0]*len(S)
    spent=[0]*len(S)
    occupied=[0]*len(T)
    filled=[0]*len(T)
    patterns={
        3:[[2,1],[1,1,1]],
        4:[[3,1],[2,2],[2,1,1],[1,1,1,1]],
        5:[[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]],
    }
    for row in records:
        assert len(row)==5 and all(type(x)==int for x in row)
        i,g,p,w,z=row
        assert 0<=i<len(S) and 0<=g<len(T) and (i,g)!=(0,hole)
        assert z>0 and 2<=p<=T[g][2] and w>=0
        if w:
            assert any(sum(c)==p and p*(p-1)-sum(x*x for x in c)==w
                       for c in patterns[p])
        used[i]+=z*p
        spent[i]+=z*w
        occupied[g]+=z*p
        filled[g]+=z*(p+w)
    for i,(M,U) in enumerate(S):
        assert used[i]<=M and spent[i]<=U
    for g,(X,K,e) in enumerate(T):
        assert occupied[g]<=K and filled[g]>=X

def classify(a,b):
    c=a+b-1
    L=c-1
    R=(a*b*c+L+c-1)//(L+c)
    E=a*b-R
    assert b>=a>=7 and c<(a-1)*(b-1)
    # Largest canonical index in the increasing range 1,...,a-1.
    s=1
    while s+1<a and (s+1)*(L-s)<=E:s+=1
    if E<=s*L:return 'canonical'
    if R==(a*(2*b+1)+3)//4 and b>=11:return 'four'
    if transport(a,b):return 'overflow stars'
    if (a,b) in joint:return 'joint residual'
    return 'locked packets'

def main():
    A=json.loads(Path(__file__).with_name('first_gap_packets.json').read_text())
    locked={(a,b):rows for a,b,rows in A}
    assert len(locked)==len(A)
    used=set();J=set()
    cnt=Counter()
    digest=hashlib.sha256()
    for a in range(7,116):
        for b in range(a,(a-1)*(2*a-3)//2+1):
            z=classify(a,b)
            cnt[z]+=1
            digest.update(('%d %d %s\n'%(a,b,z)).encode())
            if z=='locked packets':
                assert (a,b) in locked,(a,b)
                check(a,b,locked[a,b])
                used.add((a,b))
            if z=='joint residual':J.add((a,b))
    assert set(locked)==used and J==joint
    print('bounded pairs',sum(cnt.values()),'SHA256',digest.hexdigest())
    for k,v in sorted(cnt.items()):print(k,v)
    print('PASS; also run first_gap_residual.py for',sorted(J))

if __name__=='__main__':main()
