"""All-size prefix packing and source-root exclusion, using exact arithmetic.
Inputs: the mandatory blocks proved in the preceding first-high-frontier report.
The cutoffs are for enumeration only; every omitted tail has a proved bound.
"""
from math import isqrt,prod
from fractions import Fraction as F
from functools import lru_cache
from collections import defaultdict,Counter
from array import array
import json

C=2_000_000
S=array('I',range(C+2))
for i in range(2,isqrt(C+1)+1):
    if S[i]==i:
        for j in range(i*i,C+2,i):
            if S[j]==j:S[j]=i
# Independent prime sieve; factorization and order computation are exact.
Q=bytearray(b'\1')*(C+2);Q[:2]=b'\0\0'
for i in range(2,isqrt(C+1)+1):
    if Q[i]:Q[i*i::i]=b'\0'*(((C+1-i*i)//i)+1)
assert all(bool(Q[p])==(p>=2 and S[p]==p) for p in range(C+2))
PRIMES=[p for p in range(2,C+2) if Q[p]]

def fac(n):
    orig=n;out=[]
    while n>1:
        p=S[n];k=0
        while n%p==0:n//=p;k+=1
        out.append((p,k))
    assert prod(p**k for p,k in out)==orig and all(Q[p] for p,k in out)
    return out

def prime(n):return n>=2 and all(n%p for p in PRIMES if p*p<=n)

def retain(p):
    if p<=5 or p%3!=1:return False
    for q in PRIMES[:25]:
        if p%q==0:return p==q
    d=p-1;s=0
    while d%2==0:d//=2;s+=1
    for b in (2,3,5,7,11,13,17):
        x=pow(b,d,p)
        if x in (1,p-1):continue
        for _ in range(s-1):
            x=x*x%p
            if x==p-1:break
        else:return False
    return True

def v2(n):return (n&-n).bit_length()-1

def upper_scaled(f):return -(-f.numerator*10**15//f.denominator)
def lower_scaled(f):return f.numerator*10**15//f.denominator

BASE=((19,37,73),(7,13,103),(79,157,313),(199,397),(127,),(499,))
BLOCKS={
 '487':((31,61,487),)+BASE,
 '1951':((31,61,1951),(19,37,73,1459,2917),(7,13,103,823),(79,157,313,2503),(199,397),(127,2539),(499,997,1993),(1249,),(1279,),(1999,),(4999,),(5119,),(8191,))}

def build(mode,cut):
    blocks=BLOCKS[mode];forbid={1951 if mode=='487' else 487}
    required={p for b in blocks for p in b}
    locks={q:p for b in blocks for q,p in zip(b,b[1:])}
    G={};ch={};fp={};mask={};leaves=[]
    for p in range(7,cut+1,6):
        if p in forbid or not Q[p]:continue
        cs=[];tree={p};bits=0;f=F(p+1,p)
        for q,k in fac(p+1):
            if q in (2,5):continue
            if k!=1 or q not in G or not tree.isdisjoint(G[q]) or locks.get(q,p)!=p:break
            cs.append(q);tree.update(G[q]);bits|=mask[q];f*=fp[q]
        else:
            if not cs:bits=1<<len(leaves);leaves.append(p)
            G[p]=frozenset(tree);ch[p]=tuple(cs);fp[p]=f;mask[p]=bits
    assert required<=G.keys()
    return G,ch,fp,mask,leaves,required

def high_leaves(B,H,W):
    ls=sorted(2**h*5**w-1 for h in range(1,H+1) for w in range(W+1) if (h+w)%2 and 2**h*5**w-1>B and retain(2**h*5**w-1))
    return ls,3*(F(5,4*2**H)+F(1,4*5**W))

def prefix():
    B=100_000;D=1_000_000
    G,ch,fp,mask,leaves,required=build('1951',D)
    L=[p for p in leaves if p<=B];full=(1<<len(L))-1
    mp={}
    for p,cs in ch.items():
        if p>B:
            for q in cs:
                if q<=B:mp.setdefault(q,p)
    raw=[(p,mask[p],fp[p]*F(mp.get(p,D+1)+1,mp.get(p,D+1)-1)) for p in G if p<=B]
    ls,eta=high_leaves(B,24,12)
    tail=prod(F(p+1,p-1) for p in ls)/(1-eta)
    def target():
        a=2+sum(v2(p+1) for p in required)
        return a,F(3,2)/(1+F(1,2**a))/(1+F(1,5**41))
    def options(absent=frozenset(),collapse=False):
        need=[(mask[p],p) for p in required];mand=0
        for m,p in need:mand|=m
        rows=[(p,m,z) for p,m,z in raw if not absent&G[p] and not any(m&b and r not in G[p] for b,r in need)]
        if collapse:
            best={}
            for p,m,z in rows:
                if m not in best or z>best[m][2]:best[m]=(p,m,z)
            rows=list(best.values())
        by=defaultdict(list)
        for p,m,z in rows:
            for i in range(len(L)):
                if m>>i&1:by[1<<i].append((p,m,z))
        return by,mand
    def upper_solver(absent=frozenset()):
        by,mand=options(absent,True)
        @lru_cache(None)
        def best(rem):
            if not rem:return F(1)
            k=rem&-rem;v=F(0) if k&mand else best(rem^k)
            for p,m,z in by[k]:
                if m&rem==m:v=max(v,z*best(rem^m))
            return v
        return best(full)*tail
    forcing=[]
    while True:
        a,T=target();assert upper_solver()>=T
        forced=[]
        for p,m,z in raw:
            if p not in required:
                u=upper_solver({p})
                if u<T:forced.append([p,upper_scaled(u)])
        if not forced:break
        forcing.append({'a_min':a,'forced':forced});required.update(p for p,u in forced)
    assert sorted(p for row in forcing for p,u in row['forced'])==[2557,5077,5113]
    a,T=target();assert a==98
    def enumerate_prefix(reverse):
        by,mand=options()
        def bit(rem):return 1<<(rem.bit_length()-1) if reverse else rem&-rem
        @lru_cache(None)
        def best(rem):
            if not rem:return F(1)
            k=bit(rem);v=F(0) if k&mand else best(rem^k)
            for p,m,z in by[k]:
                if m&rem==m:v=max(v,z*best(rem^m))
            return v
        c=Counter();maxf=F(0);maxroots=0;witness=()
        def visit(rem,f,u,roots):
            nonlocal maxf,maxroots,witness
            c['nodes']+=1
            if f>=F(3,2):c['overshoot']+=1;return
            if u*best(rem)*tail<T:c['gap_reject']+=1;return
            if not rem:
                c['terminal']+=1
                assert f<T
                if f>maxf:maxf=f;witness=tuple(sorted(roots))
                maxroots=max(maxroots,len(roots));return
            k=bit(rem)
            if not k&mand:visit(rem^k,f,u,roots)
            for p,m,z in by[k]:
                if m&rem==m:visit(rem^m,f*fp[p],u*z,roots+(p,))
        visit(full,F(1),F(1),())
        return maxf,maxroots,witness,dict(c)
    f,R,w,c1=enumerate_prefix(False);g,J,z,c2=enumerate_prefix(True)
    assert (f,R,w,c1['terminal'])==(g,J,z,c2['terminal'])
    assert R==20 and c1['terminal']==10638 and f<T
    ls,eta=high_leaves(B,40,25);gap=(T-f)/T
    def bound(r):return F(2*R,r-1)+sum((F(2,p-1) for p in ls if p>=r),eta)
    lo=B;hi=2**29;assert bound(hi)<gap
    while hi-lo>1:
        m=(hi+lo)//2
        if bound(m)<gap:hi=m
        else:lo=m
    assert hi==36199498 and bound(hi)<gap<=bound(hi-1)
    return required,{'B':B,'D':D,'eligible':len(G),'low':len(raw),'leaves':len(L),'forced_rounds':forcing,'mandatory':sorted(required),'a_min':a,'max_prefix_fraction':str(f),'max_prefix_upper_scaled':upper_scaled(f),'witness_roots':w,'max_roots':R,'forward':c1,'reverse':c2,'gap_lower_scaled':lower_scaled(gap),'next_strict_upper':hi,'tail_upper_scaled':upper_scaled(bound(hi)),'refined_tail_candidates':len(ls)}

@lru_cache(None)
def order(b,p):
    d=p-1
    for q,k in fac(d):
        while d%q==0 and pow(b,d//q,p)==1:d//=q
    assert pow(b,d,p)==1 and all(pow(b,d//q,p)!=1 for q,k in fac(d))
    return d

def divisors(n):
    a=[1]
    for q,k in fac(n):a=[x*q**i for x in a for i in range(k+1)]
    return a

# These paths are divisibility certificates, not factorization of the whole source.
PATHS={83:[13063537,6531769,23,3],80923:[12469586917,1888759,23,3]}
for q,path in PATHS.items():
    assert q%2 and all(prime(p) for p in path)
    assert pow(2,2*q,path[0])==path[0]-1
    assert all((p+1)%r==0 for p,r in zip(path,path[1:]))

def roots_test(mode,required_extra):
    G,ch,fp,mask,leaves,required=build(mode,C)
    required.update(required_extra)
    assert required<=G.keys()
    locked={q:p for p in required for q in ch[p]}
    out=[]
    for b,v in ((2,4),(5,2)):
        table=defaultdict(list)
        for p in PRIMES:
            if p>C or p in (2,5) or (p-1)%v:continue
            d=order(b,p)
            if d%v==0 and d//v%2==1:table[d//v].append(p)
        rows=[]
        forbidden=[3,5] if b==2 else [3,5,7,13,19,29,31,37,11497,18013,11071]
        for p in G:
            if p>1_000_000:break
            o=order(b,p)
            if o%v or o//v%2!=1:continue
            d=o//v;n=2*d if b==2 else d
            assert pow(b,n,p)==p-1
            reason=None
            for q in forbidden:
                if d%q==0:reason=['forbidden_divisor',q];break
            if reason is None and b==5:
                for q,k in fac(d):
                    if q%3!=1:reason=['five_prime_mod3',q];break
            if reason is None and b==2:
                for q,path in PATHS.items():
                    if d%q==0:reason=['explicit_collision_path',q,path];break
            if reason is None:
                seen={}
                for r in [r for dd in divisors(d) for r in table.get(dd,[]) if not (b==5 and r==3)]:
                    assert pow(b,n,r)==r-1
                    if r not in G:reason=['ineligible',r];break
                    if r in locked:reason=['locked',r,locked[r]];break
                    hit=G[r]&seen.keys()
                    if hit:
                        q=min(hit);reason=['root_collision',seen[q],r,q];break
                    for q in sorted(required):
                        if G[q]&G[r] and q not in G[r]:reason=['mandatory_conflict',r,q,min(G[q]&G[r])];break
                    if reason:break
                    seen.update({q:r for q in G[r]})
            assert reason is not None,(mode,b,p,d)
            rows.append({'p':p,'d':d,'reason':reason})
        out.append({'base':b,'candidates':len(rows),'reasons':dict(Counter(x['reason'][0] for x in rows)),'rows':rows})
    return {'branch':mode,'eligible':len(G),'low':sum(p<=1_000_000 for p in G),'sources':out}

if __name__=='__main__':
    required,P=prefix()
    A=roots_test('487',set());B=roots_test('1951',required)
    print(json.dumps({'prefix':P,'root_exclusions':[A,B],'large_paths':PATHS},sort_keys=True,indent=2))
