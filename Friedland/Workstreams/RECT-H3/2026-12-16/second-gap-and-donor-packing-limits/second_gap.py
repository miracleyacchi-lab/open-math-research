#!/usr/bin/env python3
"""Exact second-gap arithmetic cover and packet verification; assertions required."""
from collections import Counter
import json,hashlib
from pathlib import Path
assert __debug__
joint={(11,17)}

def ceil(x,y):return (x+y-1)//y

def graph(a,b,c,R):
    M=[(i+1)*R//a-i*R//a for i in range(a)]
    K=[b-m for m in M]
    d=[M[i]+M[(i+1)%a]-b for i in range(a)]
    e=[c-M[g]-M[g-1] for g in range(a)]
    X=[K[g]*e[g]-R+M[g]+M[g-1] for g in range(a)]
    assert min(M)>0 and min(K)>0 and min(d)>=0 and min(e)>=3
    assert max(d)==1 and sum(M)==R
    assert sum(x*y for x,y in zip(M,d))-sum(X)==R*(a+b-2)-c*(a*b-R)
    return M,K,d,e,X

def transport(G):
    M,K,d,e,X=G
    D=sum(d)
    a=len(M)
    S=[m for m,f in zip(M,d) if f]
    sig=sum(S)-sum(X)
    assert sig>=0
    return (a>=8 and D>=4 and D<=a<=2*D and min(X)>=6
            and min(S)-ceil(sig,D)>=9
            and sum(X)-3*(D+a-1)>=max(max(S)+2*max(X),2*max(S)+max(X))
            and all(2*ceil(x,y)<=k for x,y,k in zip(X,e,K)))

def check(G,records):
    M,K,d,e,X=G
    a=len(M)
    used=[0]*a
    spent=[0]*a
    filled=[0]*a
    loads=[[] for g in range(a)]
    patterns={
        3:[[2,1],[1,1,1]],
        4:[[3,1],[2,2],[2,1,1],[1,1,1,1]],
        5:[[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]],
    }
    for row in records:
        assert len(row)==5 and all(type(x)==int for x in row)
        i,g,p,w,z=row
        assert 0<=i<a and 0<=g<a and (g-i)%a>=2 and d[i]==1
        assert z>0 and 2<=p<=e[g] and w>=0
        if w:
            cs=[c for c in patterns[p] if sum(c)==p and p*(p-1)-sum(x*x for x in c)==w]
            assert len(cs)==1
            weights=sorted([p-x+1 for x in cs[0] for y in range(x)],reverse=True)
        else:weights=[2]*p
        assert len(weights)==p and sum(weights)==2*p+w
        used[i]+=p*z
        spent[i]+=w*z
        filled[g]+=(p+w)*z
        loads[g].extend([weights]*z)
    for i in range(a):
        assert used[i]<=M[i] and spent[i]<=max(0,-X[(i+1)%a])
    for g in range(a):
        S=[0]*e[g]
        for W in sorted(loads[g],reverse=True):
            for j,x in enumerate(W):S[j]+=x
            S.sort()
        assert filled[g]>=X[g] and max(S)<=K[g]

def classify(a,b,locked):
    c=a+b
    L=c-2
    R=ceil(a*b*c,L+c)
    E=a*b-R
    assert b>=a>=9 and c<(a-1)*(b-1)
    if R%a==0:return 'divisible'
    s=1
    while s+1<a and (s+1)*(L-s)<=E:s+=1
    if E<=s*L:return 'canonical'
    if R==ceil(a*(2*b+2),4) and b>=14:return 'four'
    G=graph(a,b,c,R)
    if transport(G):return 'transport'
    if (a,b) in joint:return 'joint residual'
    check(G,locked[a,b])
    return 'locked packets'

def main():
    A=json.loads(Path(__file__).with_name('second_gap_packets.json').read_text())
    locked={(a,b):rows for a,b,rows in A}
    assert len(locked)==len(A)
    used=set();J=set()
    cnt=Counter()
    digest=hashlib.sha256()
    for a in range(9,116):
        for b in range(a,(2*a-1)*(2*a-2)//2+1):
            z=classify(a,b,locked)
            cnt[z]+=1
            digest.update(('%d %d %s\n'%(a,b,z)).encode())
            if z=='locked packets':used.add((a,b))
            if z=='joint residual':J.add((a,b))
    assert set(locked)==used and J==joint
    print('bounded pairs',sum(cnt.values()),'SHA256',digest.hexdigest())
    for k,v in sorted(cnt.items()):print(k,v)
    print('PASS; also run second_gap_residual.py for',sorted(J))

if __name__=='__main__':main()
