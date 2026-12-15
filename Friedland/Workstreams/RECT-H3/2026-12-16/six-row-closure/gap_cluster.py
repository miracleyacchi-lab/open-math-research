#!/usr/bin/env python3
"""Exact SECTOR cluster replay. Run normally (not python -O), beside gap_data.json."""
from collections import Counter
from functools import lru_cache
from itertools import permutations,product
from math import gcd
from pathlib import Path
import hashlib,json,random
import numpy as np
assert __debug__

def parameters(a,b,t,M):
    L=a+b-2
    c=L+t
    R=(a*b*c+L+c-1)//(L+c)
    assert len(M)==a and sum(M)==R and min(M)>0 and max(M)<b
    K=[b-m for m in M]
    d=[M[h]-K[(h+1)%a] for h in range(a)]
    e=[c-M[g]-M[g-1] for g in range(a)]
    N=[R-M[g]-M[g-1] for g in range(a)]
    X=[K[g]*e[g]-N[g] for g in range(a)]
    return M,K,d,e,N,X

def chart(D):
    M,K,d,e,N,X=D
    return min(M)>=max(K) and min(d)>=0 and min(e)>0 and max(d)<min(K)

def pooled(K,e,A,ordinary):
    if any(p>e and p*(e-n)<3*e for p,n in A):
        return False
    occupied=sum(n for p,n in A if p<e)
    if occupied>K:
        return False
    small=sum(p*n for p,n in A if p<e)
    large=sum(p*n for p,n in A if p>=e)
    return small+min(large,(K-occupied)*e)+ordinary>=K*e

def rank(A):
    # Integer elimination: unnormalized entries have size <= 1008+rows*1008^2.
    A=A.copy()%1009
    h,w=A.shape
    assert max(h,w)<10000
    i=0
    for j in range(w):
        if i==h:break
        z=np.flatnonzero(A[i:,j]%1009)
        if not z.size:continue
        k=i+int(z[0])
        A[[k,i]]=A[[i,k]]
        A[i,j:]%=1009
        f=A[i+1:,j]*pow(int(A[i,j]),-1,1009)%1009
        A[i+1:,j:]-=f[:,None]*A[i,j:]
        i+=1
    return i

@lru_cache(None)
def local(K,e,A):
    Q=1009
    rng=random.Random(7)
    def vec(n):
        return np.array([rng.randrange(Q) for _ in range(n)],dtype=np.int64)
    B=[]
    assert max(K,e)<=100 and all(p<=100 for p,n in A)
    for p,n in A:
        Y=vec(p*K).reshape(p,K)
        Z=vec(p*e).reshape(p,e)
        W=vec((n-1)*p).reshape(n-1,p)
        W[:,0]=(-W[:,1:].sum(1))%Q
        assert rank(W)==n-1 and not np.any(W.sum(1)%Q)
        v=vec(p)
        for i in range(p):
            s=np.array([int(v[j]-v[i])*pow(j-i,-1,Q)%Q if j!=i else 0
                        for j in range(p)],dtype=np.int64)
            U=np.vstack((Y[i],(W*s[None,:])@Y%Q))
            B.append((U[:,:,None]*Z[i][None,None,:]).reshape(n,K*e)%Q)
    B=np.vstack(B)
    return rank(B),hashlib.sha256(B.astype('<u2').tobytes()).hexdigest()

def check(a,b,t,M,P,certs=None):
    D=parameters(a,b,t,M)
    if not chart(D):return False
    M,K,d,e,N,X=D
    if len(P)!=a or any(len(r)!=a for r in P):return False
    if any(type(x)!=int for x in M+sum(P,[])):return False
    for h in range(a):
        if min(P[h])<0 or sum(P[h])>M[h] or P[h][h] or P[h][(h+1)%a]:return False
    for g in range(a):
        A=tuple(sorted((P[h][g],d[h]+1) for h in range(a) if P[h][g]))
        if any(p<n or n<2 for p,n in A):return False
        ordinary=N[g]-sum(p for p,n in A)
        if ordinary<0 or ordinary+sum(p*n for p,n in A)<K[g]*e[g]:return False
        if pooled(K[g],e[g],A,ordinary):continue
        if certs is None:return False
        r,digest=local(K[g],e[g],A)
        if r+ordinary<K[g]*e[g]:return False
        certs.append((a,b,t,g,K[g],e[g],A,r,K[g]*e[g]-ordinary,digest))
    return True

# Search below supplies witnesses only. Successful outputs are independently
# checked by check(); no completeness or optimality of the search is assumed.
@lru_cache(None)
def cycles(a):
    ret=[]
    for tail in permutations(range(1,a)):
        I=(0,)+tail
        edges=[tuple(g for g in range(a) if (g-I[r])%a>=2 and (g-I[r-1])%a>=2)
               for r in range(a)]
        for G in product(*edges):
            if len(set(G))==a:
                ret.append((I,G))
                if len(ret)==16:return ret
    return ret

@lru_cache(None)
def offsets(a,h):
    words=[p for p in product(range(-1,3),repeat=a) if sum(p)==h and
           all(p<=p[j:]+p[:j] for j in range(a))]
    words.sort(key=lambda p:sum(x*x for x in p))
    return words

def ranges(m,d,e,short):
    n=d+1
    ps=[(0,0)]
    if n<=e:ps.append((n if short else e,e))
    if n<e:
        lo=max(e,(3*e+e-n-1)//(e-n))
        if lo<=m:
            if ps[-1][1]+1>=lo:ps[-1]=(ps[-1][0],m)
            else:ps.append((lo,m))
    return ps

@lru_cache(None)
def pairs(m,d,e,f,short):
    A=ranges(m,d,e,short)
    B=ranges(m,d,f,short)
    return sorted(((max(u,m-y),min(v,m-x)) for u,v in A for x,y in B
                   if max(u,m-y)<=min(v,m-x)),reverse=True)

def candidate(D,I,G,short):
    M,K,d,e,N,X=D
    a=len(M)
    rows=[]
    for i,g,j in zip(I,G,G[1:]+G[:1]):
        ps=pairs(M[i],d[i],e[j],e[g],short) if d[i] else [(0,0)]
        if not ps:return
        rows.append((d[i],ps,d[i]*M[i]-X[g]))
    xp=10**9
    while True:
        old=xp
        W=[]
        for n,ps,s in rows:
            if s+xp<0:return
            x=(s+xp)//n if n else 0
            for u,v in ps:
                if u<=x:
                    x=min(v,x)
                    break
            else:return
            xp=x*n
            W.append(x)
        if xp==old:break
        assert 0<=xp<old
    P=[[0]*a for _ in range(a)]
    for h,i in enumerate(I):
        if d[i]:
            P[i][G[h]]=M[i]-W[h]
            P[i][G[(h+1)%a]]=W[h]
    return P

def find(a,b,t,R):
    m,h=divmod(R,a)
    w=tuple((i+1)*h//a-i*h//a for i in range(a))
    for o in [w]+offsets(a,h):
        M=[m+x for x in o]
        D=parameters(a,b,t,M)
        if not chart(D):continue
        for short in (False,True):
            for I,G in cycles(a):
                P=candidate(D,I,G,short)
                if P is not None and check(a,b,t,M,P):return M,P

def prior(a,b,t,R):
    L=a+b-2
    c=L+t
    E=a*b-R
    if R==(a*(2*b+t)+3)//4 and b>=3*t+8:return 'four'
    if 2*L-2<=E<=2*L:return 'nonnegative'
    if a%2==0 and R%(a//2)==0:return 'even-cycle'
    if c//gcd(R,c)<=3:return 'denominator'

def replay():
    data=json.loads(Path(__file__).with_name('gap_data.json').read_text())
    high=[tuple(x) for x in data['t_ge_21']]
    assert len(high)==len(set(high))==97
    locked={(a,b,t):(M,P) for a,b,t,M,P in data['allocations']}
    assert len(locked)==len(data['allocations'])==106
    used=set()
    certs=[]
    for kind,triples in [('low',[(a,b,t) for a,lo in ((5,41),(6,31)) for t in range(1,21)
                     for b in range(lo,((a*t-1)*(2*a-4+t))//2+1)]),('listed',high)]:
        cnt=Counter()
        digest=hashlib.sha256()
        for a,b,t in triples:
            L=a+b-2
            c=L+t
            R=(a*b*c+L+c-1)//(L+c)
            assert a in (5,6) and a<=b<c<(a-1)*(b-1) and (t<=20)==(kind=='low')
            key=(a,b,t)
            if b<=(40 if a==5 else 30):
                label='earlier-window'
            elif key in ((6,39,27),(6,42,30)):
                label='joint.py'
            elif key in locked:
                M,P=locked[key]
                before=len(certs)
                assert check(a,b,t,M,P,certs),key
                label='locked-local' if len(certs)>before else 'locked-pooled'
                used.add(key)
            else:
                label=prior(a,b,t,R)
                if not label:
                    z=find(a,b,t,R)
                    assert z,key
                    M,P=z
                    assert check(a,b,t,M,P)
                    label='cycles'
            row=[a,b,t,label]
            if label in ('locked-local','locked-pooled','cycles'):row+=[M,P]
            digest.update((json.dumps(row,separators=(',',':'))+'\n').encode())
            cnt[a,label]+=1
        print(kind,len(triples),'SHA256',digest.hexdigest())
        for (a,k),v in sorted(cnt.items()):print(a,k,v)
    assert used==set(locked)
    print('Local tests: a b t g K ell [(p,n)] rank required SHA256-u16le')
    for item in certs:print(*item)
    print('PASS',len(certs),'local tests;',local.cache_info().currsize,'distinct matrices')
    print('The two "joint.py" entries additionally require that separate replay.')

if __name__=='__main__':
    replay()
