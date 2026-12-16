#!/usr/bin/env python3
"""Verify the exact residuals after near12.js. Run: python3 near12.py < near12.log"""
import hashlib, json, sys
from collections import Counter
from functools import lru_cache
assert __debug__
def ceil(x, y):
    return (x + y - 1) // y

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

def gen_graph(a, b, t, M):
    c = a + b - 2 + t
    R = sum(M)
    K = [b - m for m in M]
    d = [M[i] + M[(i + 1) % a] - b for i in range(a)]
    e = [c - M[g] - M[g - 1] for g in range(a)]
    X = [K[g] * e[g] - R + M[g] + M[g - 1] for g in range(a)]
    return (M, K, d, e, X)

def packet_slots(a, M, K, e, d, edges):
    loads = [[0] * e[i] for i in range(a)]
    for h, k, p, w in sorted(edges, key=lambda edge: d[edge[0]] + edge[3], reverse=True):
        W = loads[k]
        j = d[h]
        if p > len(W):
            return False
        W.sort()
        for n in range(p):
            W[n] += j + 1 + w // p
    return all((max(W) <= k for W, k in zip(loads, K)))

def fill(a, b, t, variant=0, D=None):
    M, K, d, e, X = D or graph(a, b, t)
    X = X[:]
    edges = []
    seed = variant // 16
    sources = sorted((i for i in range(a) if d[i] > 0), key=lambda i: (-d[i], (i * (1 if seed % 2 == 0 else -1) + seed // 2) % a))
    cap = sum((M[i] * d[i] for i in sources))
    F = [cap - M[i] * d[i] - M[i - 1] * d[i - 1] for i in range(a)]

    def score(k):
        if variant & 1:
            return (X[k] * cap // max(1, F[k]), X[k])
        return (X[k], -F[k])
    for h in sources:
        j = d[h]
        p = j + 1
        left = M[h]
        for k in range(a):
            if k not in (h, (h + 1) % a):
                F[k] -= j * M[h]
        while left >= p:
            k = max((i for i in range(a) if i != h and i != (h + 1) % a), key=score)
            if X[k] <= 0:
                break
            q = min(left, max(p, (X[k] + (j - 1 if variant & 2 else 0)) // j))
            if variant & 4 and X[k] - j * q == 1 and (q >= p + 1):
                q -= 1
            if 0 < left - q < p:
                q = left - p if left >= 2 * p and (not variant & 8) else left
            X[k] -= j * q
            left -= q
            while q >= 2 * p:
                edges.append((h, k, p, 0))
                q -= p
            edges.append((h, k, q, 0))
    if max(X) > 0:
        return None
    if not packet_slots(a, M, K, e, d, edges):
        return None
    return edges

def verify(a, b, t, D, edges):
    """Recompute margins and slot assignments on an unmodified owner table."""
    M = D[0]
    assert len(M) == a and sum(M) == ceil(a * b * (a + b - 2 + t), 2 * (a + b - 2) + t)
    M, K, d, e, X = gen_graph(a, b, t, M)
    assert min(M) > 0 and min(K) > 0 and (min(d) >= 0) and (min(e) > 0)
    used = [0] * a
    slots = [[0] * eg for eg in e]
    for h, k, p, w in sorted(edges, key=lambda edge: -d[edge[0]]):
        assert 0 <= h < a and 0 <= k < a and (k not in (h, (h + 1) % a))
        assert 1 <= d[h] and d[h] + 1 <= p <= e[k] and (w == 0)
        used[h] += p
        X[k] -= d[h] * p
        slots[k].sort()
        for i in range(p):
            slots[k][i] += d[h] + 1
    assert all((x <= y for x, y in zip(used, M))) and max(X) <= 0
    assert all((max(v) <= k for v, k in zip(slots, K)))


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

def main():
    logs=[json.loads(line) for line in sys.stdin if line.strip()]
    assert [row['a'] for row in logs]==list(range(12,25))
    gates=Counter()
    hashes=hashlib.sha256()
    for row in logs:
        a=row['a']
        assert row['lo']==65 and row['hi']==599
        assert sum(row['counts'].values())==sum((a+b-2)-10 for b in range(65,600))
        assert set(row['counts'])<=set('canonical div four split shift_split mix rep charged shift_rep fail'.split())
        fail=row['fail']
        assert len(fail)==row['counts'].get('fail',0)==len(set(map(tuple,fail)))
        gates.update(row['counts'])
        for b,t in fail:
            assert 65<=b<=599 and 5<=t<=a+b-8
            if t<=15:
                D=graph(a,b,t)
                for v in range(16):
                    edges=fill(a,b,t,v,D)
                    if edges is not None:break
                assert edges is not None, (a,b,t)
                verify(a,b,t,D,edges)
                cert=edges
                gates['plain']+=1
            else:
                cert=proposal(a,b,t)
                validate(a,b,t,*cert)
                gates['paired']+=1
            hashes.update((str((a,b,t,cert))+'\n').encode('ascii'))
    n=gates.pop("fail")
    assert n==gates['paired']+gates['plain']
    print('triples',sum(gates.values()),'gates',sorted(gates.items()))
    print('residual records',n,'SHA256',hashes.hexdigest())
if __name__=='__main__':main()
