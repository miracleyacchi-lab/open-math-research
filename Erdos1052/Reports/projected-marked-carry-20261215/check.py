"""Exact arithmetic controls for projected carry lemma; no bounded H2 search."""
from collections import Counter
from itertools import product
from math import prod
from fractions import Fraction
from random import Random
from functools import lru_cache
import sympy as sp

rng=Random(1052)
count=Counter()
def add(a,b):
    out=a.copy()
    for i,x in b.items():out[i]=out.get(i,0)+x
    return {i:x for i,x in out.items() if x}
def scale(a,k,j=0):return {i+j:x*k for i,x in a.items() if x*k}
def mul(a,b):
    out={}
    for i,x in a.items():
        for j,y in b.items():out[i+j]=out.get(i+j,0)+x*y
    return {i:x for i,x in out.items() if x}
def val(a,b):return sum(x*b**i for i,x in a.items())
def norm(a):return sum(map(abs,a.values()))
def quot(u,b):
    r={}; carry=0
    for i in range(max(u),0,-1):
        carry=u.get(i,0)+b*carry
        if carry:r[i-1]=carry
    assert u.get(0,0)+b*carry==0
    assert mul(r,{0:-b,1:1})==u
    return r
def carry(b,u,r,lo,hi,s,budget,mod):
    n=hi-lo
    assert n>0 and all(r.get(i,0)%mod for i in range(lo,hi))
    runs=[]
    for i in range(lo,hi):
        if i==lo or u.get(i,0):runs.append(1)
        else:
            assert r[i-1]==b*r[i]
            runs[-1]+=1
    assert len(runs)<=s
    assert sum(b**d-1 for d in runs)<=(b-1)*norm(r)<=norm(u)<=budget
    assert b**n*s**s<=(s+budget)**s
    count['protected carry profiles']+=1

# forest represented by rows indexed 0...n-1; children point toward larger index.
def inspect(rows,roots,B,D,exps,only_small=True):
    c=[];hs=[]
    for i,(h,w,ch) in enumerate(rows):
        u=h if B==2 else w
        k=exps[i];assert 0<=k<=u
        c.append((5**w if B==2 else 2**h)*B**(u-k))
        hs.append(h)
        assert c[-1]>=1 and c[-1]*B**k>=2
    marked={i for i,x in enumerate(exps) if x}
    @lru_cache(None)
    def terminals(i):
        t=tuple(v for j in rows[i][2] for v in terminals(j))
        return t or ((i,) if i in marked else ())
    terminal={t for i in roots for t in terminals(i)}
    assignment={i:rng.choice(terminals(i)) for i in sorted(marked)}
    @lru_cache(None)
    def rec(i):
        ch=rows[i][2]
        p={0:1};C=c[i];vertices={i}
        terms=[(frozenset({i}),c[i],exps[i])]
        for j in ch:
            q,A,V,T=rec(j)
            p=mul(p,q);C*=A;vertices.update(V)
            if only_small:
                terms=[(A1|B1,a*b,k+l) for A1,a,k in terms for B1,b,l in T]
        p=add(scale(p,c[i],exps[i]),{0:-1})
        if only_small:terms.append((frozenset(),-1,0))
        Z=Counter(assignment[v] for v in vertices&marked if c[v]==1)
        G=prod(2+Z[t] for t in terminals(i))
        assert norm(p)+1<=C*G
        assert val(p,B)>0
        count['subtree norm profiles']+=1
        if c[i]==1:count['unit coefficient rows']+=1
        return p,C,vertices,terms
    P={0:D};C=1
    terms=[(frozenset(),D,0)]
    for i in roots:
        p,A,V,T=rec(i);P=mul(P,p);C*=A
        if only_small:
            terms=[(A1|B1,a*b,k+l) for A1,a,k in terms for B1,b,l in T]
    K=Counter(assignment.values())
    Z=Counter(assignment[v] for v in marked if c[v]==1)
    J=prod(2+Z[t] for t in terminal)
    S=prod(1+K[t] for t in terminal)
    M=prod(1+k for k in Counter(exps[v] for v in marked).values())
    assert norm(P)+D<=D*C*J and len(P)<=min(S,M,2**len(marked))
    assert Fraction(J,S)<=Fraction(3,2)**len(terminal)
    if only_small:
        rebuilt={};ideals=set();degrees=set()
        for A,a,k in terms:
            A=A&marked
            assert k==sum(exps[v] for v in A)
            ideals.add(A);degrees.add(k)
            rebuilt=add(rebuilt,{k:a})
            if B==5:assert a%(D*2**sum(hs[v] for v in A))==0
        assert rebuilt==P and set(P)<=degrees and len(ideals)<=S
        # independent test: every projected ideal is exactly an ancestor-closed marked subset
        parent={j:i for i,(_,_,ch) in enumerate(rows) for j in ch}
        allowed=set()
        for bits in product((0,1),repeat=len(marked)):
            A=frozenset(v for v,z in zip(sorted(marked),bits) if z)
            ok=True
            for v in A:
                while v in parent:
                    v=parent[v]
                    if v in marked and v not in A:ok=False;break
                if not ok:break
            if ok:allowed.add(A)
        assert allowed==ideals
        if B==5 and D==2:
            for j in range(1,7):
                It=sum(sum(hs[v] for v in A)<j-1 for A in ideals)
                assert sum(x%2**j!=0 for x in P.values())<=It
                count['projected modulus controls']+=1
        count['projected ideals profiles']+=1
    count['forest norm and support profiles']+=1
    return P,C,J,min(S,M,2**len(marked)),len(terminal)

for B in (2,5):
    for _ in range(1000):
        n=rng.randrange(1,12)
        ch=[[] for i in range(n)]
        roots=[0]
        for j in range(1,n):
            if rng.randrange(4)==0:roots.append(j)
            else:ch[rng.randrange(j)].append(j)
        rows=[(rng.randrange(1,7),rng.randrange(0,5),tuple(x)) for x in ch]
        exps=[]
        for h,w,_ in rows:
            u=h if B==2 else w
            exps.append(rng.randrange(u+1) if rng.randrange(3) else u)
        inspect(rows,roots,B,3 if B==2 else 2,exps)
    # larger deep chains, wide trees, unit coefficient cases, many unmarked vertices
    for n in (20,40,80,160):
        for shape in ('chain','star','binary'):
            for mode in ('all','few','alternate','none'):
                ch=[[] for _ in range(n)]
                for j in range(1,n):
                    i=j-1 if shape=='chain' else 0 if shape=='star' else (j-1)//2
                    ch[i].append(j)
                rows=[(1+i%3,0 if B==2 else 1+i%3,tuple(x)) for i,x in enumerate(ch)]
                exps=[(h if B==2 else w) if mode=='all' or mode=='few' and i in (0,n-1) or mode=='alternate' and i%2==0 else 0 for i,(h,w,_) in enumerate(rows)]
                inspect(rows,[0],B,3 if B==2 else 2,exps,False)
                count['large shape profiles']+=1

# Local factorizations: every row label is prime; some local factorizations have
# multiplicity conflicts and are retained ONLY as integer-value controls.
def make(Q):
    rows=[];labels=[]
    def expand(p):
        i=len(rows);rows.append(None);labels.append(p)
        f=sp.factorint(p+1);h=f.pop(2,0);w=f.pop(5,0)
        chosen=tuple(expand(int(q)) for q,k in f.items() for _ in range(k))
        rows[i]=(h,w,chosen)
        return i
    roots=tuple(expand(int(p)) for p,k in sp.factorint(Q).items() for _ in range(k))
    return rows,roots,labels
def local(B,N,m=None):
    full=B**N+1
    D=(2 if B==5 else 3) if m is None else B**m+1
    if B==5 and m is not None:
        rows,roots,labels=make(full//D)
        if not rows:return
        exps=[w for h,w,ch in rows]
        P,C,J,S,r=inspect(rows,roots,B,1,exps,len(rows)<=12)
        assert val(P,B)==full//D
        u=add(mul({0:1,m:1},P),{0:-1,N:-1})
        rr=quot(u,B);carry(B,u,rr,m,N,2*S+1,2*C*J,2)
    else:
        assert full%D==0
        rows,roots,labels=make(full//D)
        if not rows:return
        for mode in ('all','partial','alternate'):
            exps=[]
            for i,(h,w,ch) in enumerate(rows):
                x=h if B==2 else w
                exps.append(x if mode=='all' else x//2 if mode=='partial' else x*(i%2))
            P,C,J,S,r=inspect(rows,roots,B,D,exps,len(rows)<=12)
            assert val(P,B)==full
            if max(P)>=N:continue
            u=add(P,{0:-1,N:-1});rr=quot(u,B)
            carry(B,u,rr,0,N,S+1,D*C*J+2-D,2 if B==5 else 3)
    count['local prime source or quotient profiles']+=1
    if len(set(labels))==len(labels) and (B==5 or 3 not in labels):
        count['local distinct-label controls']+=1
for e in range(1,15):local(5,e)
for a in range(3,38,2):local(2,a)
for m,t in ((1,3),(2,3),(4,3),(4,5),(4,7),(3,3),(3,5)):
    local(5,m*t,m)
for m,t in ((1,3),(1,5),(3,3),(3,5),(5,3),(5,5),(7,3)):
    local(2,m*t,m)
for k,v in sorted(count.items()):print(k,v)
print('ALL CHECKS PASS')
