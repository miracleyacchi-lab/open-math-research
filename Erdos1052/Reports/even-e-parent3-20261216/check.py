from fractions import Fraction as F
from math import isqrt
from bisect import bisect_right
S=10**12
ceil=lambda n,d:(n+d-1)//d

def logbounds(p):
    k=23 if p==3 else 11 if p<100 else 5
    u=sum((F((-1)**(j+1),j*p**j) for j in range(1,k+1)),F(0))
    l=S*(u-F(1,(k+1)*p**(k+1))); u*=S
    return l.numerator//l.denominator,ceil(u.numerator,u.denominator)
# log2 lower from 20 terms of 2*atanh(1/3), plus tail upper.
l=2*sum((F(1,(2*j+1)*3**(2*j+1)) for j in range(20)),F(0)); u=l+F(2,41*3**41)*F(9,8)
LOW=(S*l).numerator//(S*l).denominator-ceil(S,2**16)-ceil(S,5**8)
HI=ceil((S*u).numerator,(S*u).denominator)

def data(T):
    spf=list(range(T+2))
    for i in range(2,isqrt(T+1)+1):
        if spf[i]==i:
            for j in range(i*i,T+2,i):
                if spf[j]==j:spf[j]=i
    C={}
    for p in range(3,T+1,2):
        if p==5 or spf[p]!=p:continue
        v=p+1
        while v%2==0:v//=2
        while v%5==0:v//=5
        cs=[]
        while v>1:q=spf[v];cs.append(q);v//=q
        if len(cs)==len(set(cs)) and 13 not in cs and (7 not in cs or p==13):C[p]=tuple(cs)
    B=ceil(5*S,2**60)+ceil(5*S,5**31)
    primes=[p for p in range(3,1001,2) if spf[p]==p]
    for h in range(1,61):
        for w in range(31):
            v=2**h*5**w
            if v>T+1 and all((v-1)%p for p in primes):B+=ceil(4*S,v)
    return C,{p:logbounds(p) for p in C},B

def forest(T,D,q,omit3=False):
    C,L,B=D; A={}
    for p,cs in C.items():
        if p==3 and omit3:continue
        if p!=3 and p%3!=1 and p!=q:continue
        if any(c not in A or (c==3 and p!=q) for c in cs):continue
        A[p]=cs
    if (q and q not in A) or 13 not in A:return None
    ps=list(A);up={p:[] for p in ps}
    for p,cs in A.items():
        for c in cs:up[c].append(p)
    dp={};caps={}
    for p in reversed(ps):
        base=ceil(2*S,max(T,2*p-2)) if p!=13 else 0
        u=base;vals=[]
        for v in reversed(up[p]):u=max(u,dp[v]);vals.append(u)
        dp[p]=L[p][1]+u;caps[p]=(up[p],vals[::-1],base)
    leaves=[p for p in ps if not A[p]]
    return A,dp,caps,leaves

def envelope(T,D,q,omit3=False):
    f=forest(T,D,q,omit3)
    return -1 if f is None else D[2]+sum(f[1][p] for p in f[3])

D3=data(3000)
assert envelope(3000,D3,0)<LOW and envelope(3000,D3,0,True)<LOW
print('late parent/no 3 upper',envelope(3000,D3,0),envelope(3000,D3,0,True),'lower',LOW)
qs=[q for q,cs in D3[0].items() if q%3==2 and 3 in cs]
D=data(30000)
res=[q for q in qs if envelope(30000,D,q)>=LOW]
assert res==[11,23,29,47,59,113];print('candidate parent set',len(qs),res)
# A tighter, exact compatible-prefix certificate for q=113.
T=30000;q=113; A,dp,caps,leaves=forest(T,D,q); L=D[1];B=D[2];ps=list(A)
suffix=[0]*(len(leaves)+1)
for j in range(len(leaves)-1,-1,-1):suffix[j]=suffix[j+1]+dp[leaves[j]]
def cap(c,roots):
    s=B+suffix[bisect_right(leaves,c)]
    for p in roots:
        if p==13:continue
        qs,us,base=caps[p];j=bisect_right(qs,c)
        s+=min(ceil(2*S,max(c,2*p-2)),us[j] if j<len(qs) else base)
    return s
required={3,7,13,q,*A[q]};nodes=surv=0

def rec(i,roots,lo,hi,sel):
    global nodes,surv
    nodes+=1
    if lo>HI:return
    if required<=sel and hi+cap(T,roots)>=LOW:surv+=1
    for j in range(i,len(ps)):
        p=ps[j]
        if any(z<p and z not in sel for z in required) or hi+cap(p-1,roots)<LOW:break
        cs=set(A[p])
        if cs<=roots:rec(j+1,(roots-cs)|{p},lo+L[p][0],hi+L[p][1],sel|{p})
rec(0,set(),0,0,set());assert surv==0
print('q=113 exact prefix',nodes,surv)
# Direct order, not a probabilistic prime test. All p also passed SPF.
def order(a,p):
    x=1
    for j in range(1,p):
        x=x*a%p
        if x==1:return j
orders=[order(2,q) for q in res]
assert orders==[10,11,28,23,58,28]
assert pow(5,2,13)==12 and pow(2,6,13)==12 and pow(2,10,41)==40 and pow(2,14,29)==28 and pow(2,14,113)==112
assert (41+1)%7==0 and (13+1)%7==0
print('orders',orders,'PASS')
