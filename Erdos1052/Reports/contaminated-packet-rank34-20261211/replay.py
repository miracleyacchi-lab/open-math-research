from array import array
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F
from math import isqrt,prod
import hashlib,sys
from sympy import isprime, primerange
BASE={7,13,19,31,37,61,73,79,103,127,157,199,313,397,499,1951}
EXTRA={823,1459,2503,2539,997,1993,1249,1279,1999,4999,5119,8191,2917,2557,5077,5113}
B=10**6
T=F(3,2)/(1+F(1,2**38))/(1+F(1,5**41))
U=F(300000001,300000000)**2

def prefix(ind):
    if ind:
        sieve=bytearray(b'\x01')*(B+2);sieve[:2]=b'\x00\x00'
        for p in range(2,isqrt(B+1)+1):
            if sieve[p]:sieve[p*p::p]=b'\x00'*(((B+1-p*p)//p)+1)
        prime=lambda p: bool(sieve[p]); ps=[p for p in range(2,10001) if prime(p)]
        def fac(n):
            out=[]
            for p in ps:
                if p*p>n:break
                if n%p==0:
                    k=0
                    while n%p==0:n//=p;k+=1
                    out.append((p,k))
            if n>1:out.append((n,1))
            return out
    else:
        sp=array('I',range(B+2))
        for p in range(2,isqrt(B+1)+1):
            if sp[p]==p:
                for j in range(p*p,B+2,p):
                    if sp[j]==j:sp[j]=p
        prime=lambda p:p>=2 and sp[p]==p;ps=[p for p in range(2,10001) if prime(p)]
        def fac(n):
            out=[]
            while n>1:
                p=sp[n];k=0
                while n%p==0:n//=p;k+=1
                out.append((p,k))
            return out
    core=BASE|EXTRA;locks={}
    for p in core:
        for q,k in fac(p+1):
            if q not in (2,5):
                assert k==1 and locks.get(q,p)==p; locks[q]=p
    G={};M={};I={};V={};leaves=[]
    for p in range(7,B+1,6):
        if p==487 or not prime(p):continue
        t={p};m=0;i=0;v=F(p+1,p);children=0
        for q,k in fac(p+1):
            if q in (2,5):continue
            if k!=1 or q not in G or locks.get(q,p)!=p or t&G[q]:break
            t.update(G[q]);m|=M[q];i+=I[q];v*=V[q];children+=1
        else:
            if children:i+=1
            else:m=1<<len(leaves);leaves.append(p)
            G[p]=frozenset(t);M[p]=m;I[p]=i;V[p]=v
    assert core<=G.keys()
    mand=0;need=[]
    for p in core:mand|=M[p];need.append((M[p],p))
    rows=[p for p in G if all(not(M[p]&m) or q in G[p] for m,q in need)]
    by=defaultdict(list)
    for p in rows:
        x=M[p]
        while x:
            b=x&-x;x^=b;by[b].append(p)
    H,W=40,25
    high=[p for h in range(1,H+1) for w in range(W+1) if (h+w)%2==1 and (p:=2**h*5**w-1)>B and not any(p!=q and p%q==0 for q in ps)]
    eta=2*(F(5,4*2**H)+F(1,4*5**W))
    cap=U*prod(F(p+1,p) for p in high)/(1-eta)
    def bit(rem):return 1<<(rem.bit_length()-1) if ind else rem&-rem
    @lru_cache(None)
    def best(rem,k):
        if k<0:return F(0)
        if not rem:return F(int(k==0))
        b=bit(rem);out=F(0) if b&mand else best(rem^b,k)
        for p in by[b]:
            if M[p]&rem==M[p] and I[p]<=k:out=max(out,V[p]*best(rem^M[p],k-I[p]))
        return out
    out=[]
    def visit(rem,k,f,roots):
        if f>=F(3,2) or f*best(rem,k)*cap<T:return
        if not rem:
            assert k==0;out.append((tuple(sorted(roots)),f));return
        b=bit(rem)
        if not b&mand:visit(rem^b,k,f,roots)
        for p in by[b]:
            if M[p]&rem==M[p] and I[p]<=k:visit(rem^M[p],k-I[p],f*V[p],roots+(p,))
    visit((1<<len(leaves))-1,28,F(1),())
    out.sort(); print('prefix',len(out),hashlib.sha256(repr([r for r,f in out]).encode()).hexdigest(),flush=True)
    return out

def candidates(B2,ind):
    # Independent exact trial for all surviving candidates <=B2, using primes <=sqrt(B2).
    # Upper screen via exact deterministic sympy isprime for <2^64.
    ps=list(primerange(2,isqrt(B2)+1)) if ind else None
    vals=[]; tail=F(0);w=0
    def exactprime(p):
        if not ind:return isprime(p)
        for q in ps:
            if q*q>p:return True
            if p%q==0:return p==q
        return True
    while 2*5**w<=B2+1:
        h=1
        while 2**h*5**w<=B2+1:
            p=2**h*5**w-1
            if p>B and (h+w)%2==1 and exactprime(p):vals.append(p)
            h+=1
        tail+=F(4,2**h*5**w);w+=1
    tail+=F(5,2*5**w) # sum_{w>=w0} sum_{h>=1} 2/(2^h*5^w) = (5/2)/5^w
    return sorted(vals),tail

from bisect import bisect_left

def rootscreen(rows,cut,ind):
    hi,_=candidates(cut//2,ind)
    # All possible children are low frontier roots or high leaves.
    # No large internal child: both large nonleaves are true roots.
    options={}; tested=set(); good=set()
    primes=list(primerange(2,isqrt(cut)+1)) if ind else []
    def prime(n):
        if not ind:return isprime(n)
        for p in primes:
            if p*p>n:return True
            if n%p==0:return n==p
        return True
    for roots,f in rows:
        pool=sorted(set(roots)|set(hi),reverse=ind)
        got=set()
        def dfs(start,J):
            if J>1:
                M=2*J
                while M<=cut+1:
                    q=M-1
                    if q>300_000_000 and q%12==1:
                        if q not in tested:
                            tested.add(q)
                            # If q-1=4*s*k, s>75M, then k<=cut/300M.
                            for k in range(1,(q-1)//300_000_000+1):
                                if (q-1)%(4*k):continue
                                s=(q-1)//(4*k)
                                if s>75_000_000 and s%2 and pow(2,2*s,q)==q-1 and prime(s) and prime(q):
                                    good.add(q);break
                        if q in good:got.add(q)
                    M*=5
            for i in range(start,len(pool)):
                p=pool[i]
                if 2*J*p<=cut+1:dfs(i+1,J*p)
        dfs(0,1);options[roots]=tuple(sorted(got))
    print('root cut',cut,'tested',len(tested),'good',len(good),'options',sum(map(len,options.values())),flush=True)
    print('good roots',sorted(good),flush=True)
    return options

def subsets(v):
    out=[F(1)]
    for p in v:out += [x*F(p+1,p) for x in out]
    return out

def count_refine(rows,root_options,cut,leafcut,ind):
    vals,tail=candidates(leafcut,ind);a=subsets(vals[::2] if ind else vals[:len(vals)//2]);b=sorted(subsets(vals[1::2] if ind else vals[len(vals)//2:]));
    # Missing roots each >cut. Use bound (1+1/cut)^2 even if one or both small.
    cap=F(cut+1,cut)**2/(1-tail)
    results=[]
    for roots,f in rows:
        opts=root_options[roots]; rs=[()]+[(q,) for q in opts]+[(p,q) for i,p in enumerate(opts) for q in opts[i+1:]]
        cnt=0
        for comb in rs:
            base=f*prod(F(q+1,q) for q in comb)
            for x in a:
                z=base*x
                cnt+=max(0,bisect_left(b,F(3,2)/z)-bisect_left(b,T/(z*cap)))
        if cnt:results.append((roots,cnt))
    print('surviving low prefixes',len(results),'total extensions',sum(c for _,c in results),'leaf count',len(vals),'tail',float(tail),flush=True)
    print('digest',hashlib.sha256(repr(results).encode()).hexdigest(),flush=True)
    return results

import subprocess,tempfile,pathlib
with tempfile.TemporaryDirectory() as t:
    exe=str(pathlib.Path(t)/'screen')
    subprocess.run(['g++','-O3','-std=c++17','exponent_screen.cpp','-o',exe],check=True)
    p=subprocess.run([exe],check=True,capture_output=True,text=True)
    q=subprocess.run([exe,'independent'],check=True,capture_output=True,text=True)
    assert p.stdout==q.stdout and p.stderr==q.stderr
    assert p.stderr.strip()=='2658461 221601 55289 14 0'
    rows=[tuple(map(int,x.split())) for x in p.stdout.splitlines()]
    print('exponent screen',p.stderr.strip(),flush=True)
    count=0
    for q,d,L in rows:
        for w in range(L,isqrt((q-1)//2)+1,L):
            z=2*5**w-1
            assert pow(2,q,z)!=1 and pow(5,q,z)!=z-1
            count+=1
    assert count==18
    print('mixed tests',count,'both congruences fail',flush=True)
a=prefix(False);b=prefix(True);assert a==b and len(a)==39
x=rootscreen(a,2**34,False);y=rootscreen(b,2**34,True);assert x==y
assert set().union(*(set(v) for v in x.values()))=={3274790437,6701465713}
for q,s0 in [(3274790437,90966401),(6701465713,139613869)]:
    ss=[s for k in range(1,(q-1)//300000000+1) if (q-1)%(4*k)==0 for s in [(q-1)//(4*k)] if s>75000000 and isprime(s) and pow(2,2*s,q)==q-1]
    assert ss==[s0] and 2*(2*s0+1)<=3*200000000
empty={roots:() for roots,f in a}
x=count_refine(a,empty,2**34,2**40,False);y=count_refine(b,empty,2**34,2**40,True);assert x==y
assert len(x)==33 and sum(c for _,c in x)==40849
print('PASS all-size conditional refinements, not actual UPN solutions')
