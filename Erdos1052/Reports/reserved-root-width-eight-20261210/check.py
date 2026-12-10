#!/usr/bin/env python3
"""Two independent exact forest enumerations; no primality heuristic."""
from fractions import Fraction as Q
from math import isqrt, prod
from functools import lru_cache
from collections import defaultdict
import json

B=2**20
K=7
TARGET=Q(2**19,2**18+1)/(1+Q(1,5**41))
V=Q(B+2,B)
LOCKS=(13,313)

def tail_by_w():
    z=Q(0);w=0
    while 2*5**w<=B+1:
        h=1+w%2
        while 2**h*5**w<=B+1:h+=2
        z+=Q(8,3*2**h*5**w);w+=1
    for t in (w,w+1):z+=Q(8,3*2**(1+t%2)*5**t)*Q(25,24)
    return z

def tail_by_h():
    z=Q(0);h=1
    while 2**h<=B+1:
        w=0 if h%2 else 1
        while 2**h*5**w<=B+1:w+=2
        z+=Q(2,2**h*5**w)*Q(25,24);h+=1
    for t in (h,h+1):z+=Q(2,2**t*5**(0 if t%2 else 1))*Q(25,24)*Q(4,3)
    return z

def primary():
    # Full SPF sieve, intrinsic leaf bitmask, recursive minimal-charge count.
    sp=list(range(B+2))
    for p in range(2,isqrt(B+1)+1):
        if sp[p]==p:
            for n in range(p*p,B+2,p):
                if sp[n]==n:sp[n]=p
    trees={};L=[];options=defaultdict(dict)
    for p in range(3,B+1,2):
        if p==5 or sp[p]!=p:continue
        x=p+1;fs={}
        while x>1:
            t=sp[x];fs[t]=fs.get(t,0)+1;x//=t
        fs.pop(2);w=fs.pop(5,0)
        if any(e!=1 or t not in trees for t,e in fs.items()):continue
        m=0;c=0;f=Q(p+1,p);bad=p if p%3==2 else 0
        for t in fs:
            n,k,z,q=trees[t]
            if m&n or (bad and q):break
            m|=n;c+=k;f*=z;bad=bad or q
        else:
            if not fs:m=1<<len(L);L.append(p)
            c=max(c,int(w>0));trees[p]=(m,c,f,bad)
            if p==3:continue
            key=(m,c);opt=options[bad];opt[key]=max(opt.get(key,Q(0)),f*V)
    by=defaultdict(list)
    for (m,c),f in options[0].items():
        for i in range(len(L)):
            if m>>i&1:by[i].append((m,c,f))
    @lru_cache(None)
    def dp(m,k):
        if not m:return Q(1)
        i=(m&-m).bit_length()-1
        ans=dp(m^(1<<i),k)
        for n,c,f in by[i]:
            if c<=k and m&n==n:ans=max(ans,f*dp(m^n,k-c))
        return ans
    allmask=(1<<len(L))-1;z=tail_by_w();out={}
    for p in LOCKS:
        m,c,f,bad=trees[p];assert not bad
        free=allmask^m^trees[3][0]
        base=Q(4,3)*f*dp(free,K-c)/(1-z)
        unrestricted=Q(4,3)*f*dp(free,len(L)-c)/(1-z)
        caps={}
        for q,opts in options.items():
            if not q:continue
            caps[q]=max([Q(0)]+[f*v*dp(allmask^m^n,K-c-k)/(1-z) for (n,k),v in opts.items() if not n&m and c+k<=K])
        out[p]=(base,unrestricted,caps)
    return out,(len(trees),L,len(options[0]),len(options)-1,sum(len(t) for q,t in options.items() if q)),dp.cache_info().currsize

def independent():
    # Eratosthenes primality and trial factorization, actual vertex sets,
    # explicit minimal marked vertex sets, largest-leaf packing recursion.
    prime=bytearray(b'\1')*(B+2);prime[:2]=b'\0\0'
    for p in range(2,isqrt(B+1)+1):
        if prime[p]:prime[p*p:B+2:p]=b'\0'*((B+1-p*p)//p+1)
    small=[p for p in range(2,isqrt(B+1)+1) if prime[p]]
    def factors(n):
        out=[]
        for p in small:
            if p*p>n:break
            while n%p==0:out.append(p);n//=p
        if n>1:out.append(n)
        return out
    trees={};L=[];opts=defaultdict(dict)
    for p in range(3,B+1,2):
        if p==5 or not prime[p]:continue
        fs=factors(p+1);cs=[t for t in fs if t not in (2,5)]
        if len(set(cs))!=len(cs) or any(t not in trees for t in cs):continue
        A={p};M=set();leaves=set()
        for t in cs:
            X,Y,Z=trees[t]
            if A&X:break
            A|=X;leaves|=Y;M|=Z
        else:
            bad=[t for t in A if t%3==2]
            if len(bad)>1:continue
            if not cs:leaves={p};L.append(p)
            if not M and 5 in fs:M.add(p)
            trees[p]=(frozenset(A),frozenset(leaves),frozenset(M))
            if p==3:continue
            key=(frozenset(leaves),len(M));q=bad[0] if bad else 0
            f=prod(Q(t+1,t) for t in A)*V
            opts[q][key]=max(opts[q].get(key,Q(0)),f)
    by=defaultdict(list)
    for (A,c),v in opts[0].items():
        for p in A:by[p].append((A,c,v))
    @lru_cache(None)
    def dp(A,k):
        if not A:return Q(1)
        p=max(A);best=dp(A-{p},k)
        for C,c,v in by[p]:
            if c<=k and C<=A:best=max(best,v*dp(A-C,k-c))
        return best
    allset=frozenset(L);z=tail_by_h();out={}
    for p in LOCKS:
        A,M,C=trees[p];c=len(C);f=prod(Q(t+1,t) for t in A)
        free=allset-M-{3}
        base=Q(4,3)*f*dp(free,K-c)/(1-z)
        unrestricted=Q(4,3)*f*dp(free,len(L)-c)/(1-z)
        caps={}
        for q,options in opts.items():
            if not q:continue
            caps[q]=max([Q(0)]+[f*v*dp(allset-M-N,K-c-k)/(1-z) for (N,k),v in options.items() if not N&M and c+k<=K])
        out[p]=(base,unrestricted,caps)
    return out,(len(trees),L,len(opts[0]),len(opts)-1,sum(len(t) for q,t in opts.items() if q)),dp.cache_info().currsize

def up(x,n=12):
    k=(x.numerator*10**n+x.denominator-1)//x.denominator
    return str(k//10**n)+'.'+str(k%10**n).zfill(n)

def threshold(cap):
    R=TARGET/cap;assert R>1
    t=(R+1)/(R-1);q=t.numerator//t.denominator+1
    assert cap*Q(q+1,q-1)<TARGET
    assert cap*Q(q,q-2)>=TARGET
    return q

if __name__=='__main__':
    A,stats,s1=primary();C,stats2,s2=independent();assert A==C and stats==stats2
    assert tail_by_h()==tail_by_w()
    out={'B':B,'width':K,'trees':stats[0],'leaves':stats[1],'good_options':stats[2],'q_labels':stats[3],'q_options':stats[4],'memo_states':[s1,s2],'tail':str(tail_by_w()),'cases':{}}
    for p,(cap,unrestricted,caps) in A.items():
        assert cap*V<TARGET
        qs=sorted(q for q,f in caps.items() if f>=TARGET)
        out['cases'][str(p)]={'upper':up(cap),'q_threshold':threshold(cap),'unrestricted_upper':up(unrestricted),'small_q_survivors':qs,'largest_rejected_upper':up(max((v for v in caps.values() if v<TARGET),default=Q(0))),'exact_upper':str(cap)}
    assert out['cases']['13']['small_q_survivors']==[11,23,29,47,59]
    assert out['cases']['313']['small_q_survivors']==[11,23,29,47,59,149,191,239,383,479,599,617,761,1499,1523,2381,4937,5843,6143]
    out['unrestricted_13_threshold']=threshold(A[13][1])
    # Generalization using prior deletion of other repeated-base charge paths.
    t=Q(1,2**17);zr=t+Q(15,4)*t/(1-t)
    q=65537;gen=A[313][0]*Q(q+1,q-1)/((1-zr)*(1-t*t))
    assert gen<TARGET
    out['general_bound_313']=up(gen*(1+Q(1,5**41)))
    assert A[13][1]*Q(2**21+2,2**21)<TARGET
    out['PASS']=True
    print(json.dumps(out,sort_keys=True))
