#!/usr/bin/env python3
"""Replay scalar SECTOR witnesses. Run normally (not -O), with the companion Node log via stdin."""
import sys, json
from functools import lru_cache
from itertools import product
from math import gcd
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

def check(a,b,t,M,P):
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
        return False
    return True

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

def fast(a,b,t):
    L=a+b-2;c=L+t; R=(a*b*c+L+c-1)//(L+c)
    m,h=divmod(R,a)
    w=tuple((i+1)*h//a-i*h//a for i in range(a))
    olist=[w]+[o for o in product(range(2), repeat=a) if sum(o)==h and all(o<=o[j:]+o[:j] for j in range(a))]
    for o in olist:
        M=[m+x for x in o]
        D=parameters(a,b,t,M)
        if not chart(D):continue
        for short in (False,True):
            for j in range(1,a):
                if gcd(a,j)!=1:continue
                I=[j*r%a for r in range(a)]
                for k in range(2,a):
                    if (j+k)%a<2:continue
                    G=[(x+k)%a for x in I]
                    P=candidate(D,I,G,short)
                    if P is not None and check(a,b,t,M,P):return M,P

special=[[9,72,4,[36,37,37,37,38,37,36,37,37],[[2,25],[8,11],[12,14],[17,23],[22,5],[25,32],[27,32],[32,5],[42,29],[43,9],[47,32],[49,5],[54,5],[55,31],[64,30],[69,7],[75,29],[77,8]]],[9,76,5,[40,38,39,39,39,39,39,39,40],[[5,23],[6,17],[13,15],[17,23],[23,25],[26,14],[29,27],[34,12],[36,8],[42,31],[46,3],[52,36],[56,39],[66,12],[67,27],[73,25],[75,15]]],[9,121,6,[61,63,61,62,62,62,62,62,62],[[4,32],[5,29],[14,24],[15,39],[24,20],[25,41],[34,25],[35,37],[36,46],[44,16],[45,30],[46,32],[55,17],[56,45],[65,11],[66,51],[75,31],[76,31]]],[9,121,7,[63,62,61,62,62,62,62,62,63],[[2,44],[7,19],[9,21],[14,41],[19,39],[26,22],[27,16],[34,46],[42,28],[44,34],[46,26],[47,36],[57,29],[58,33],[67,29],[68,33],[75,37],[78,26]]],[9,123,6,[62,64,63,62,63,63,63,63,63],[[6,47],[7,15],[16,29],[17,35],[18,53],[26,10],[27,62],[37,50],[38,13],[47,21],[48,42],[57,35],[58,28],[67,45],[68,18],[77,53],[78,10]]],[9,125,6,[63,64,64,65,64,64,63,64,64],[[4,20],[6,43],[13,21],[14,43],[18,27],[25,37],[29,28],[33,37],[43,25],[44,39],[46,41],[53,23],[54,63],[64,47],[65,17],[75,47],[77,17]]],[9,153,4,[77,77,77,77,77,78,78,78,78],[[2,2],[4,61],[6,14],[12,64],[14,4],[16,4],[17,5],[19,46],[25,31],[27,5],[29,18],[35,54],[36,25],[38,43],[39,3],[43,6],[45,16],[47,31],[48,27],[52,4],[54,13],[57,22],[59,43],[64,57],[65,6],[69,15],[76,78]]],[10,68,10,[36,37,35,36,36,36,36,36,36,37],[[7,19],[9,17],[14,21],[17,16],[28,25],[29,10],[31,15],[36,21],[43,15],[48,21],[50,17],[54,19],[60,15],[65,21],[72,17],[76,19],[82,21],[85,15],[91,11],[93,26]]],[10,88,4,[44,46,45,44,45,45,45,45,45,45],[[6,25],[9,19],[10,30],[17,16],[21,19],[28,26],[32,11],[39,33],[40,17],[43,28],[51,21],[54,24],[62,9],[65,36],[73,34],[76,11],[84,33],[87,12],[98,45]]],[10,90,4,[45,45,45,45,46,47,46,47,46,47],[[30,2],[32,10],[36,30],[39,3],[41,35],[42,5],[43,6],[50,7],[54,36],[58,4],[60,20],[62,16],[68,4],[69,6],[73,47],[82,28],[83,4],[85,7],[87,7],[91,33],[92,7],[94,4],[98,3]]],[10,121,7,[63,62,61,62,62,62,62,62,62,63],[[6,37],[9,26],[10,24],[17,38],[21,33],[28,28],[32,49],[39,13],[40,13],[43,49],[51,29],[54,33],[62,45],[65,17],[73,41],[76,21],[84,28],[87,34],[95,32],[98,31]]],[10,149,6,[75,77,75,76,76,76,76,76,76,76],[[4,40],[5,35],[15,31],[16,46],[26,29],[27,46],[37,35],[38,41],[48,25],[49,51],[50,61],[59,15],[60,33],[61,43],[71,19],[72,57],[82,12],[83,64],[93,38],[94,38]]],[10,151,6,[76,78,77,76,77,77,77,77,77,77],[[5,47],[6,29],[16,28],[17,50],[28,77],[38,23],[39,53],[40,46],[49,31],[50,49],[51,28],[61,35],[62,42],[73,77],[83,18],[84,59],[94,48],[95,29]]],[10,153,6,[77,79,78,77,78,78,78,78,78,78],[[2,22],[4,55],[15,34],[18,45],[26,35],[29,43],[36,66],[38,11],[40,40],[47,38],[51,41],[54,37],[62,21],[63,57],[73,39],[79,39],[80,56],[85,22],[91,34],[97,44]]]]
solutions={}
for a,b,t,M,edges in special:
    P=[[0]*a for i in range(a)]
    for j,n in edges:
        assert 0<=j<a*a and n>0 and P[j//a][j%a]==0
        P[j//a][j%a]=n
    assert (a,b,t) not in solutions
    solutions[a,b,t]=(M,P)
logs=[json.loads(line) for line in sys.stdin if line.strip()]
assert [r['a'] for r in logs]==[9,10]
for r in logs:
    a=r['a']; actual=[]; totals=[0,0]
    assert r['counts']['fail']==len(r['failures'])==len({tuple(x) for x in r['failures']})
    for b,t in r['failures']:
        if (a,b,t) in solutions:
            M,P=solutions.pop((a,b,t));totals[1]+=1
        else:
            answer=fast(a,b,t)
            if not answer:
                actual.append([a,b,a+b-2+t]); continue
            M,P=answer;totals[0]+=1
        assert check(a,b,t,M,P)
    print(f"a={a} scalar={totals[0]} stored={totals[1]} remaining={actual}")
    assert actual==([] if a==9 else [[10,65,116],[10,67,119],[10,68,122]])
assert not solutions
