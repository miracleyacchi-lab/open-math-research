"""All-high-tail caps for the internal 3-supplier when 13 is a frozen root.
No exponent search. B=16384, refined B=65536 for r=149.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
import json

def isprime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def factors(n):
    out=[]; d=2
    while d*d<=n:
        while n%d==0:out.append(d);n//=d
        d+=1
    if n>1:out.append(n)
    return out

def tail(B):
    g=Q(0);t=0
    while 2*5**t<=B+1:
        z=2*5**t
        while z<=B+1:z*=2
        g+=Q(2,z);t+=1
    return g+Q(5,4*5**t)

def T(a):return Q(2*2**a*5**41,(2**a+1)*(5**41+1))

def prepare(B):
    ps=[p for p in range(3,B+1,2) if p!=5 and isprime(p)]
    return ps,{p:[q for q in factors(p+1) if q not in (2,5)] for p in ps}

def cap(r,B,prepared):
    ps,ch=prepared;G=tail(B);U=Q(B+2,B)
    assert 0<2*G<1
    trees={};leaves=[]
    for p in ps:
        if p in (7,13) or (p%3==2 and p!=r):continue
        cs=ch[p]
        if len(cs)!=len(set(cs)) or any(q not in trees for q in cs):continue
        m=0;f=Q(p+1,p);s={p}
        if not cs:m=1<<len(leaves);leaves.append(p)
        for q in cs:
            mm,ff,ss=trees[q]
            if m&mm:break
            m|=mm;f*=ff;s|=ss
        else:trees[p]=(m,f,s)
    if r not in trees:return {'r':r,'status':'impossible_subtree'}
    opts={};req=[]
    for p,(m,f,s) in trees.items():
        if r in s:req.append((m,f*U,p))
        elif 3 not in s:opts[m]=max(opts.get(m,Q(0)),f*U)
    bybit={1<<i:[] for i in range(len(leaves))}
    for m,v in opts.items():
        for b in bybit:
            if m&b:bybit[b].append((m,v))
    @lru_cache(None)
    def dp(mask):
        if not mask:return Q(1)
        b=mask&-mask
        return max([dp(mask^b)]+[v*dp(mask^m) for m,v in bybit[b] if m&mask==m])
    full=(1<<len(leaves))-1
    val=max(f*dp(full^m) for m,f,p in req)
    C=Q(16,13)*val/(1-2*G)
    ub=next((a-1 for a in range(1,50) if C<T(a)),None)
    return {'r':r,'B':B,'status':'closed' if ub is not None and ub<14 else 'open','trees':len(trees),'leaves':len(leaves),'required_trees':len(req),'G':str(G),'cap':str(C),'a_upper':ub}

def main():
    small=prepare(16384);big=prepare(65536)
    rows=[cap(r,65536 if r==149 else 16384,big if r==149 else small) for r in range(7,665) if r%3==2 and isprime(r)]
    out={'cases':len(rows),'impossible_subtrees':sum(x['status']=='impossible_subtree' for x in rows),'closed':[x['r'] for x in rows if x['status']=='closed'],'open':[x['r'] for x in rows if x['status']=='open'],'threshold14':str(T(14)),'rows':rows}
    assert out['open']==[11,23,29,47,59]
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()
