#!/usr/bin/env python3
"""Closed lower rectangle: exact ordinary, Hall, split and charged packet sieve."""
from pathlib import Path
from math import gcd
import json
import packets31
from collections import Counter
from functools import lru_cache
import hashlib

assert __debug__

def ceil(x,y):
    return (x+y-1)//y

def graph(a, b, t):
    L = a + b - 2
    c = L + t
    R = ceil(a * b * c, L + c)
    M = [(i + 1) * R // a - i * R // a for i in range(a)]
    K = [b - m for m in M]
    d = [M[i] + M[(i + 1) % a] - b for i in range(a)]
    e = [c - M[g] - M[g - 1] for g in range(a)]
    X = [K[g] * e[g] - R + M[g] + M[g - 1] for g in range(a)]
    return (M, K, d, e, X)

@lru_cache(12000)
def packet(M,d,Ka,Kb,y):
    """Return primary, secondary sorted loads and the chosen (tail count, token mask)."""
    q=min(d,M-d-1)
    if q==d-1 and y%2:
        q-=1
    k=M-q
    assert 0<=q<=d and k>=d+1 and 0<=y<=M*d
    tokens=[(k+d-1-2*j,j) for j in range(d)]+[(d+q-1-2*j,k+j) for j in range(q)]
    assert sum(w for w,j in tokens)==M*d
    bits=0
    need=y
    if min(Ka,Kb)<=d:
        forced=[(w,j) for w,j in tokens if j in (0,k)]
        if Ka<=d:
            for w,j in forced:
                need-=w
                bits|=1<<j
        tokens=[(w,j) for w,j in tokens if j not in (0,k)]
    tokens.sort()
    reach=[1]
    for w,j in tokens:
        reach.append(reach[-1]|(reach[-1]<<w))
    assert need>=0 and (reach[-1]>>need)&1
    for i in reversed(range(len(tokens))):
        if not (reach[i]>>need)&1:
            w,j=tokens[i]
            need-=w
            bits|=1<<j
    assert need==0

    # Decode the genuine derivatives afresh: one count per evaluation.
    assert bits>=0 and bits>>M==0 and not ((bits>>d)&((1<<(k-d))-1))
    sec=[]
    for j in range(k):
        prior=(bits&((1<<min(j,d))-1)).bit_count()
        sec.append(prior+max(d-j,0)*((bits>>j)&1))
    for j in range(q):
        prior=((bits>>k)&((1<<j)-1)).bit_count()
        sec.append(prior+(d-j)*((bits>>(k+j))&1))
    assert len(sec)==M and min(sec)>=0 and max(sec)<=d and sum(sec)==y
    return (sorted(d+1-z for z in sec),sorted(1+z for z in sec),q,bits)

def hall_window(a,b,t):
 M,K,d,e,X=graph(a,b,t)
 S=[m*j for m,j in zip(M,d)];T=sum(S)
 extra=T-sum(max(x,0) for x in X)
 if extra<0 or min(d)<=0:return
 assert min(M)>0 and min(K)>0 and min(e)>0
 assert sum(M)==ceil(a*b*(a+b-2+t),2*(a+b-2)+t)
 if min(M)<max(K):return
 Z=[max(x,0)+(i+1)*extra//a-i*extra//a for i,x in enumerate(X)]
 assert sum(Z)==T and all(z>=max(0,x) for z,x in zip(Z,X))
 for h in (2,3):
    if any(m<(h-1)*(j+2) for m,j in zip(M,d)):continue
    if any(ceil(m,(m-h+1)//(j+1))>min(e) for m,j in zip(M,d)):continue
    for k in range(2,a-h+1):
        ok=True
        for g in range(a):
            J=[(g-k-i)%a for i in range(h)]
            if sum(M[j] for j in J)+Z[g]+(e[g]-1)*max(d[j] for j in J)>K[g]*e[g]:
                ok=False;break
        if not ok:continue
        for i in range(a):
            deficit=-sum(S[(i-j)%a] for j in range(1,h))
            for l in range(a-h):
                deficit+=Z[(i+k+l)%a]-S[(i+l)%a]
                if deficit>0:ok=False;break
            if not ok:break
        if ok:return h,k

def first(a,b,t,k,method):
    M,K,d,e,X=graph(a,b,t)
    sig=sum(m*j for m,j in zip(M,d))-sum(X)
    A=[M[i]*d[i]-X[(i+k)%a] for i in range(a)]
    if method==0:
        C=[0]*a; y=0
        for i in reversed(range(2*a)):
            C[i%a]=y
            y=max(0,y-A[i%a])
    else:
        C=[]; y=0
        for i,x in enumerate(A):
            g=(i+k)%a
            y+=x-((g+1)*sig//a-g*sig//a)
            C.append(y)
    return [x-min(C) for x in C],M,K,d,e,X

@lru_cache(50000)
def pc(u,d,s,y,mode):
    """Search for a split packet; exact subset sums by a bit set."""
    if not 0<=y<=u*d:return
    p=u if u<=s else u-d-1
    if p>s or p<d+1:return
    q=min(d,p-d-1)-(mode%4)
    if q<0:return
    k=p-q
    coins=[(k+d+1-2*i,i-1,d+1-i,k) for i in range(1,d+1)]
    coins.extend((d+q+1-2*i,k+i-1,d+1-i,p) for i in range(1,q+1))
    if mode//4==0:coins.sort()
    if mode//4==1:coins.sort(key=lambda r:(r[1]<k,r[0]))
    if mode//4==2:coins.sort(key=lambda r:(r[1]>=k,r[0]))
    may=[1]
    for w,*_ in coins:may.append(may[-1]|(may[-1]<<w))
    if not (may[-1]>>y)&1:return
    sec=[0]*p
    mask=0
    for i in range(len(coins)-1,-1,-1):
        if (may[i]>>y)&1:continue
        w,j,n,stop=coins[i]
        y-=w
        mask|=1<<j
        sec[j]+=n
        for v in range(j+1,stop):sec[v]+=1
    assert y==0
    A=[d+1-z for z in sec]
    B=[1+z for z in sec]
    return A,B,p,k,q,mask

def fits(s,A,B,K,plain,d):
    W=sorted([0]*(s-len(A))+A)
    for j,v in enumerate(sorted(B,reverse=True)):W[j]+=v
    if plain:
        W.sort()
        for j in range(plain):W[j]+=d+1
    return max(W)<=K

def proposal(a,b,t):
    for limit,modes in ((10,1),(55,6)):
        for k in range(2,a-1):
            for charged in (0,1):
                C,M,K,d,e,X=first(a,b,t,k,charged)
                for mode in range(modes):
                    for offset in range(limit):
                        pkt=[]
                        for i in range(a):
                            g=(i+k)%a
                            z=pc(M[i],d[i],min(e[g],e[(g+1)%a]),C[i]+offset,mode)
                            if z is None:break
                            if i and not fits(e[g],z[0],pkt[-1][1],K[g],M[i]-z[2],d[i]):break
                            pkt.append(z)
                        if len(pkt)==a and fits(e[k],pkt[0][0],pkt[-1][1],K[k],M[0]-pkt[0][2],d[0]):
                            return k,[z[3:] for z in pkt]
    raise ValueError((a,b,t))

def validate(a,b,t,shift,record):
    """Decode every token and ordinary reservation afresh. No assumption on proposal."""
    M,K,d,e,X=graph(a,b,t)
    assert 2<=shift<=a-2 and len(record)==a
    assert min(M)>0 and min(K)>0 and min(d)>0 and min(e)>0
    assert min(M)>=max(K)
    arrays=[[[],[],[]] for _ in range(a)]
    D=[0]*a
    for i,(k,q,mask) in enumerate(record):
        j=d[i]
        p=k+q
        g=(i+shift)%a
        h=(g+1)%a
        assert k>=j+1 and 0<=q<=j and p<=min(e[g],e[h],M[i])
        assert mask>=0 and mask>>p==0 and ((mask>>j)&((1<<(k-j))-1))==0
        u=[1]*p
        v=[1]*p
        for label in range(k):
            # One derivative for each of the j earliest core indices other than label.
            for x in range(j+1):
                if x==label or (label>=j and x==j):continue
                dest=v if mask&(1<<min(label,x)) else u
                dest[label]+=1
        for tail in range(q):
            for h0 in range(tail):
                dest=v if mask&(1<<(k+h0)) else u
                dest[k+tail]+=1
            dest=v if mask&(1<<(k+tail)) else u
            dest[k+tail]+=j-tail
        assert all(x+y==j+2 for x,y in zip(u,v))
        arrays[g][0]=u
        arrays[h][1]=v
        rest=M[i]-p
        assert rest==0 or j+1<=rest<=e[g]
        arrays[g][2]=[j+1]*rest
        D[g]+=sum(u)-p+j*rest
        D[h]+=sum(v)-p
    assert sum(D)==sum(m*j for m,j in zip(M,d))
    for g in range(a):
        assert D[g]>=X[g]
        load=[0]*e[g]
        for arr in arrays[g]:
            assert len(arr)<=e[g]
            load.sort()
            for idx,z in enumerate(sorted(arr,reverse=True)):load[idx]+=z
        assert max(load)<=K[g],(a,b,t,g,max(load),K[g])


def centered(a,b,t):
    M,K,d,e,X=graph(a,b,t)
    if min(M+K+d+e)<1 or min(M)<max(K):return
    S=[m*j for m,j in zip(M,d)]
    sig=sum(S)-sum(X)
    assert sig>=0
    U=[];v=0
    for i in range(a):
        g=(i+2)%a
        v+=S[i]-X[g]-(g+1)*sig//a+g*sig//a
        U.append(v)
    assert v==0
    offset=(min(s-u for s,u in zip(S,U))-min(U))//2
    try:
        rec=[packet(M[i],d[i],K[(i+2)%a],K[(i+3)%a],U[i]+offset) for i in range(a)]
    except (AssertionError,ValueError):return  # search failure only
    for g in range(a):
        A,B=rec[g-2][0],rec[g-3][1]
        if max(len(A),len(B))>e[g]:return
        if any(x+y>K[g] for x,y in zip([0]*(e[g]-len(A))+A,reversed(B))):return
    return 2,[(m-q,q,mask) for m,(_,_,q,mask) in zip(M,rec)]

def verify_hall(a,b,t,h,k):
    M,K,d,e,X=graph(a,b,t)
    assert min(M+K+d+e)>=1 and min(M)>=max(K)
    assert 2<=h<=a-2 and 2<=k<=a-h
    S=[m*j for m,j in zip(M,d)]
    r=sum(S)-sum(max(0,x) for x in X)
    assert r>=0
    Z=[max(x,0)+(g+1)*r//a-g*r//a for g,x in enumerate(X)]
    assert sum(Z)==sum(S) and all(z>=max(0,x) for z,x in zip(Z,X))
    for i in range(a):
        assert M[i]>=(h-1)*(d[i]+2)
        n=(M[i]-h+1)//(d[i]+1)
        assert n>0 and M[i]<=n*min(e)
    for g in range(a):
        J=[(g-k-u)%a for u in range(h)]
        assert sum(M[i] for i in J)+Z[g]+(e[g]-1)*max(d[i] for i in J)<=K[g]*e[g]
    for i in range(a):
        for n in range(1,a-h+1):
            assert sum(Z[(i+k+u)%a] for u in range(n))<=sum(S[(i+u)%a] for u in range(1-h,n))

def verify_extra(a,b,t,shift,records):
    M,K,d,e,X=graph(a,b,t)
    assert min(M+K+d+e)>0 and min(M)>=max(K)
    assert 2<=shift<=a-2 and len(records)==a
    rows=[[] for _ in range(a)]
    for i,parts in enumerate(records):
        g=(i+shift)%a;h=(g+1)%a;j=d[i]
        assert sum(p[0] for p in parts)==M[i]
        for m,q,mask in parts:
            k=m-q
            assert k>=j+1 and 0<=q<=j and m<=min(e[g],e[h])
            assert mask>=0 and mask>>m==0 and (mask>>j)&((1<<(k-j))-1)==0
            z=[]
            for v in range(k):
                indices=[u for u in range(k) if u!=v][:j]
                z.append(sum((mask>>min(u,v))&1 for u in indices))
            for v in range(q):
                z.append(sum((mask>>(k+u))&1 for u in range(v))+(j-v)*((mask>>(k+v))&1))
            assert len(z)==m and min(z)>=0 and max(z)<=j
            rows[g].append([1+j-x for x in z])
            rows[h].append([1+x for x in z])
    for g,lists in enumerate(rows):
        assert sum(sum(xs)-len(xs) for xs in lists)>=X[g]
        slots=[0]*e[g]
        for xs in lists:
            assert len(xs)<=len(slots)
            slots.sort()
            for l,x in enumerate(sorted(xs,reverse=True)):slots[l]+=x
        assert max(slots)<=K[g]

def main():
    if not __debug__:raise RuntimeError('run without -O')
    charge=json.loads(Path(__file__).with_name('packets31.json').read_bytes())
    assert [r[:3] for r in charge]==packets31.EXPECTED and len(charge)==31
    charge={(a,b,c):rec for a,b,c,rec in charge}
    extra=json.loads(Path(__file__).with_name('lower11.json').read_bytes())
    assert len(extra)==11
    extra={(a,b,c):(k,rec) for a,b,c,k,rec in extra}
    assert len(extra)==11 and len(charge)==31 and not (extra.keys() & charge.keys())
    groups={}
    for a in range(13,25):
        for b in range(a,65):
            L=a+b-2
            for c in range(L+5,2*L-5):
                assert b<c<(a-1)*(b-1)
                R=ceil(a*b*c,L+c);E=a*b-R
                assert E==a*b*L//(L+c) and E>3*b
                groups.setdefault((a,b,E),[]).append(c)
    stats=Counter();counts=Counter();H=hashlib.sha256();tail=0
    for (a,b,E),cs in groups.items():
        L=a+b-2;R=a*b-E
        lo=max(L+5,(R-1)*L//(E+1)+1)
        hi=min(2*L-6,(a-1)*(b-1)-1,R*L//E)
        assert cs==list(range(lo,hi+1))
        j=1
        while j+1<a and (j+1)*(L-j)<=E:j+=1
        assert j*(L-j+1)<=E<(j+1)*(L-j)
        c=hi
        if E<=j*L:
            tag='canonical';cert=j
        elif R%a==0 or (a%2==0 and R%(a//2)==0):
            assert 2*R>a*b and R<a*b
            tag='divisible';cert=R%a
        else:
            while c>=lo and c//gcd(R,c)<=4:c-=1
            assert all(y//gcd(R,y)<=4 for y in range(c+1,hi+1))
            tail+=hi-c
            t=c-L
            key=(a,b,c)
            if c<lo:tag='reduced';cert=None
            elif (cert:=centered(a,b,t)) is not None:
                validate(a,b,t,*cert)
                tag='centered'
            elif (cert:=hall_window(a,b,t)) is not None:
                verify_hall(a,b,t,*cert)
                tag='Hall'
            elif key in charge:
                cert=charge.pop(key)
                packets31.verify(a,b,c,cert)
                tag='packets31'
            elif key in extra:
                cert=extra.pop(key)
                verify_extra(a,b,t,*cert)
                tag='extra'
            else:
                cert=proposal(a,b,t)
                validate(a,b,t,*cert)
                tag='split'
        stats[tag]+=1;counts[tag]+=len(cs)
        line=json.dumps([a,b,E,lo,hi,c,tag,cert],separators=(',',':'))
        H.update((line+'\n').encode('ascii'))
    assert not charge and not extra and sum(stats.values())==len(groups)
    print('intervals',sum(stats.values()),dict(sorted(stats.items())))
    print('triples by parent interval',sum(counts.values()),dict(sorted(counts.items())))
    print('reduced tails (included in triples above)',tail)
    print('SHA256 interval certificates',H.hexdigest())

if __name__=='__main__':main()
