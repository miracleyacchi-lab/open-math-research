"""Exact finite prefix certificate for the high-frontier packing bound.
The analytic tail proof in PROOF.md is essential; no H2 closure claimed.
Standard library only. No finite prime cutoff is assumed in the upper bound.
"""
from fractions import Fraction as F
from math import prod,isqrt
from itertools import combinations
from functools import lru_cache
import json,hashlib

# All finite tests use labels <= 2^24 (odd mode m<=12).
# Trial division is complete for every candidate in this script.
@lru_cache(None)
def prime(n):
    if n<2:return False
    if n%2==0:return n==2
    return all(n%d for d in range(3,isqrt(n)+1,2))

def row(p):
    n=p+1;h=w=0
    while n%2==0:n//=2;h+=1
    while n%5==0:n//=5;w+=1
    ch=[];d=3
    while d*d<=n:
        if n%d==0:
            n//=d
            if n%d==0:return None
            ch.append(d)
        d+=2
    if n>1:ch.append(n)
    return h,w,tuple(ch)

def valid(p,odd):return p not in (2,5) and (not odd or p%3!=2)
def subsets(R):
    for k in range(len(R)+1):yield from combinations(R,k)

@lru_cache(None)
def smooth(lo,hi,base=1):
    out=[];b=base
    while 2*b<=hi+1:
        v=2*b
        while v<=lo+1:v*=2
        while v<=hi+1:out.append(v-1);v*=2
        b*=5
    return tuple(out)

@lru_cache(None)
def leaf_tail(m,odd):
    B=2**m;U=4096*B
    z=sum((F(2,p-1) for p in smooth(B,U) if valid(p,odd) and prime(p)),F(0))
    W=0
    while 5**(W+1)<=U:W+=1
    z+=F(8*(W+1),U)+F(5,5**(W+1))
    assert z<1
    return z

@lru_cache(None)
def weight(J,m,odd):
    B=2**m;U=16*B;P=prod(J);b=max(U+1,2*P-1)
    for p in smooth(B,U,P):
        if p<b and valid(p,odd) and prime(p):b=p
    return F(b+1,b-1)

def weights(R,m,odd):
    r=len(R);return [F(1)]+[weight(tuple(R[i] for i in range(r) if mask>>i&1),m,odd) for mask in range(1,1<<r)]

def pack(W):
    # Positive weights allow a partition of all roots, even if some actual roots are unused.
    r=(len(W)-1).bit_length();W=W[:]
    for mask in range(1,len(W)):
        if mask.bit_count()>=2 and W[mask]<=prod(W[1<<i] for i in range(r) if mask>>i&1):W[mask]=F(1)
    @lru_cache(None)
    def dp(mask):
        if not mask:return F(1)
        bit=mask&-mask;best=W[bit]*dp(mask^bit);J=mask
        while J:
            if J&bit and J!=bit and W[J]>1:best=max(best,W[J]*dp(mask^J))
            J=(J-1)&mask
        return best
    return dp(len(W)-1)

@lru_cache(None)
def cap(R,m,odd):
    if odd:R=tuple(r for r in R if r!=3)
    return pack(weights(R,m,odd))/(1-leaf_tail(m,odd))

L=F(2)-F(1,2**35)
def keep(R,f,m,odd):
    z=leaf_tail(m,odd);B=2**m
    if f<L*(1-z-F(2*len(R),B)):return False
    return f*cap(R,m,odd)>=L

def initial(m,odd):
    B=2**m;T={};leaves=[]
    for p in range(3,B+1,2):
        if not valid(p,odd) or not prime(p):continue
        a=row(p)
        if a is None:continue
        h,w,ch=a
        if any(q not in T for q in ch):continue
        if not ch:
            leaves.append(p);T[p]=(1<<(len(leaves)-1),F(p+1,p),frozenset([p]));continue
        mask=0;f=F(p+1,p);S={p}
        for q in ch:
            t,g,vs=T[q]
            if mask&t:break
            mask|=t;f*=g;S.update(vs)
        else:T[p]=(mask,f,frozenset(S))
    by=[[(p,t,f,S) for p,(t,f,S) in T.items() if t&(1<<i) and not t&((1<<i)-1)] for i in range(len(leaves))]
    out=[];count=0
    def rec(i,mask,f,R,S):
        nonlocal count
        if f>=2:return
        if i==len(leaves):
            count+=1;R=tuple(sorted(R))
            if keep(R,f,m,odd) and (not odd or 3 in S):out.append((S,R,f))
            return
        if mask&(1<<i):rec(i+1,mask,f,R,S);return
        rec(i+1,mask,f,R,S)
        for p,t,g,v in by[i]:
            if not mask&t:rec(i+1,mask|t,f*g,R+(p,),S|v)
    rec(0,0,F(1),(),frozenset())
    return out,count,len(T)

@lru_cache(None)
def candidates(R,lo,hi,odd):
    out={}
    for ch in subsets(R):
        b=prod(ch)
        if 2*b-1>hi:continue
        for p in smooth(lo,hi,b):
            if valid(p,odd) and prime(p):out[p]=ch
    return sorted(out.items())

def extend(m,P,odd):
    B=2**m;oldB=2**(m-2);out=[];count=0
    def rec(S,R,f,lo):
        nonlocal count
        count+=1
        if f>=2:return
        if keep(R,f,m,odd):out.append((S,R,f))
        for p,ch in candidates(R,lo,B,odd):
            rec(S|{p},tuple(sorted((set(R)-set(ch))|{p})),f*F(p+1,p),p)
    for S,R,f in P:rec(S,R,f,oldB)
    assert len({S for S,R,f in out})==len(out)
    return out,count

def summary(P,m,count,trees=None):
    data=json.dumps(sorted(sorted(S) for S,R,f in P),separators=(',',':'))
    d={'m':m,'states':count,'survivors':len(P),'sha256':hashlib.sha256(data.encode()).hexdigest()}
    if trees is not None:d['trees']=trees
    return d

def partitions(xs):
    if not xs:yield ();return
    x,*rest=xs
    for p in partitions(rest):
        yield ((x,),)+p
        for i,g in enumerate(p):yield p[:i]+((x,)+g,)+p[i+1:]

def main():
    P,c,t=initial(8,True);odd=[summary(P,8,c,t)]
    for m in (10,12):
        P,c=extend(m,P,True);odd.append(summary(P,m,c))
    common=sorted(set.intersection(*(set(S) for S,R,f in P)))
    # Independent partition enumeration for exact arithmetic on six frontier roots.
    R=(7,19,31,79,127,199);tests=[]
    for m in (8,10,12):
        W=weights(R,m,True);index={r:i for i,r in enumerate(R)}
        def w(J):return W[sum(1<<index[r] for r in J)]
        vals=[prod(w(J) for J in part) for part in partitions(list(R))]
        D=pack(W);assert D==max(vals)
        I=prod(max(W[j] for j in range(1,len(W)) if j>>i&1) for i in range(len(R)))
        assert D<I
        tests.append({'m':m,'partitions':len(vals),'packing':str(D),'independent_root':str(I),'strict':True})
    P,c,t=initial(8,False);even=[summary(P,8,c,t)]
    assert 2/((1+F(1,2**40))*(1+F(1,5**41)))>L
    print(json.dumps({'status':'PASS_WITH_OPEN_PREFIXES','target':str(L),'odd_e':odd,'odd_common':common,'even_e':even,'packing_checks':tests},indent=2))
if __name__=='__main__':main()
