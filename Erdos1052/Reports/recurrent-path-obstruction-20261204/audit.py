from itertools import product,combinations
from math import prod,gcd
from fractions import Fraction as F
from collections import Counter
from random import Random
from functools import lru_cache
import json

R=Random(1052); C=Counter()

def affine_prefix(word,p):
    a,b=1,0; out=[(a,b)]
    for m in word:
        a,b=m*a%p,(m*b-1)%p
        out.append((a,b))
    return out

def comp(f,g,p):
    return f[0]*g[0]%p,(f[0]*g[1]+f[1])%p

def check_nested(word,offsets,p,all_subsets=False):
    N=0
    for r in offsets:
        assert r>0 and r+N<=len(word)
        assert all((word[r+i]-word[i])%p==0 for i in range(N))
        N+=r
    fs=affine_prefix(word,p)
    for i in range(len(offsets)):
        t=0;g=(1,0)
        for r in offsets[i:]:
            t+=r;g=comp(g,fs[r],p)
            assert fs[t]==g
            C['contiguous_compositions']+=1
    if all_subsets:
        for k in range(len(offsets)+1):
            for I in combinations(range(len(offsets)),k):
                t=sum(offsets[i] for i in I);g=(1,0)
                for i in I:g=comp(g,fs[offsets[i]],p)
                assert fs[t]==g
                C['subset_compositions']+=1
    if len(offsets)>=p:
        states={0:0};t=0
        for j,r in enumerate(offsets,1):
            t+=r;z=fs[t][1]
            if z in states:
                i=states[z];u=sum(offsets[i:j]);assert u>0 and fs[u][1]==0
                C['nested_zero_witnesses']+=1;break
            states[z]=j
        else:raise AssertionError('pigeonhole')
        assert any(v[1]==0 for v in fs[1:])
    C['nested_fixtures']+=1

def greedy(word,p):
    w=tuple(m%p for m in word);N=0;offsets=[]
    while N<len(w):
        r=next((j for j in range(1,len(w)-N+1) if w[j:j+N]==w[:N]),None)
        if r is None:break
        offsets.append(r);N+=r
        if len(offsets)==p:break
    return offsets

# Exhaustive finite residue words, independently replaying scalar states.
for p,n in ((3,10),(5,7),(7,5)):
    for word in product(range(1,p),repeat=n):
        fs=affine_prefix(word,p);z=0
        for t,m in enumerate(word,1):
            z=(m*z-1)%p;assert z==fs[t][1]
        offsets=greedy(word,p)
        if len(offsets)==p:
            assert any(f[1]==0 for f in fs[1:]);check_nested(word,offsets,p)
            C['exhaustive_return_cases']+=1
        elif all(f[1]!=0 for f in fs[1:]):
            assert len(offsets)<p;C['exhaustive_avoiding_zero']+=1
        C['exhaustive_words']+=1

# Nested words need not have equal integer multipliers, only residues.
for p in (3,5,7,11,13):
    for j in range(45):
        w=[];offsets=[]
        for k in range(p):
            S=len(w);prefix=w[:]
            gap=R.randrange(0,4) if S else R.randrange(1,4)
            w.extend(R.randrange(1,p) for _ in range(gap));r=len(w)
            w.extend(v+p*R.randrange(4) for v in prefix)
            offsets.append(r)
        check_nested(w,offsets,p,all_subsets=(p<=7 or j==0))

examples=[]
for name in ('Thue-Morse','Fibonacci','periodic','sparse_markers'):
    if name=='Thue-Morse': w=[2 if n.bit_count()%2==0 else 8 for n in range(1<<18)]
    elif name=='Fibonacci':
        s='0'
        while len(s)<(1<<18):s=''.join('01' if x=='0' else '0' for x in s)
        w=[2 if x=='0' else 8 for x in s]
    elif name=='periodic':w=[2,8,20,32]*65536
    else:w=[2 if n and n&(n-1)==0 else 8 for n in range(1<<18)]
    for p in (7,11,13,17,19,31,61,103):
        z=0;hit=None
        for i,m in enumerate(w,1):
            assert gcd(p,m)==1
            z=(m*z-1)%p
            if z==0:hit=i;break
        if name!='sparse_markers':assert hit is not None
        examples.append({'word':name,'p':p,'first_zero':hit})
        C['modular_word_examples']+=1

@lru_cache(None)
def factor(n):
    a=n;out=[];d=2
    while d*d<=a:
        if a%d==0:
            k=0
            while a%d==0:a//=d;k+=1
            out.append((d,k))
        d=3 if d==2 else d+2
    if a>1:out.append((a,1))
    assert prod(q**k for q,k in out)==n
    return tuple(out)

def prime(p):return p>=2 and factor(p)==((p,1),)

def children(p):return tuple(q for q,k in factor(p+1) if q not in (2,5))

def language(P):
    P=set(P);ch={p:children(p) for p in P};par={}
    for p in P:
        assert p not in (2,5) and prime(p)
        assert all(k==1 for q,k in factor(p+1) if q not in (2,5))
        for q in ch[p]:
            assert q in P and q not in par;par[q]=p
    leaves=[p for p in sorted(P) if not ch[p]];words=[]
    for p in leaves:
        w=[p+1];q=p
        while q in par:
            r=par[q];w.append((r+1)//q);q=r
        words.append(tuple(w))
    return words,par

def complexity(P):
    words,par=language(P);L={}
    for w in words:
        for n in range(1,len(w)+1):
            L.setdefault(n,set()).update(w[i:i+n] for i in range(len(w)-n+1))
    return max([0]+[len(v)-n for n,v in L.items()]),len(words),L,par

# Exact complete ordinary descendant closures, not full perfect-number solutions.
G={}
for p in range(3,20000,2):
    if p==5 or not prime(p):continue
    S={p};ok=True
    for q,k in factor(p+1):
        if q in (2,5):continue
        if k!=1 or q not in G or S&G[q]:ok=False;break
        S|=G[q]
    if not ok:continue
    G[p]=S;d,L,Lang,par=complexity(S)
    assert L<=d+1
    P=set()
    for q in sorted(S):
        P.add(q);d0,L0,Lang0,_=complexity(P)
        assert d0<=d and all(v<=Lang[n] for n,v in Lang0.items())
        C['complexity_prefix_monotonicity']+=1
    for q in sorted(S):
        path=[q];v=q;word=[]
        while v in par:
            u=par[v];m=(u+1)//v;assert gcd(m,q)==1
            word.append(m);v=u;path.append(v)
        fs=affine_prefix(word,q)
        assert all(fs[i][1]==v%q for i,v in enumerate(path))
        assert all(v%q for v in path[1:])
        assert len(greedy(word,q))<q
        C['actual_prime_paths']+=1
    C['complete_ordinary_trees']+=1

# Small complete gap-search examples; exact integer arithmetic.
# Guards fail OPEN, and do not enter the proof of theoretical termination.
def gap_search(K,T,guard=20000):
    L=K+1;counts=Counter();min_gap=T-1;maxlabel=0
    def visit(P,f,roots):
        nonlocal min_gap,maxlabel
        counts['nodes']+=1
        if counts['nodes']>guard:raise RuntimeError('OPEN: resource guard')
        gap=T-f;assert gap>0
        min_gap=min(min_gap,gap/2)
        B=1+int(4*L*T/gap)
        if B>10**10:raise RuntimeError('OPEN: exploratory numerical guard')
        old=max(P,default=2);R=sorted(roots)
        subsets=[()]
        for q in R:subsets += [s+(q,) for s in subsets]
        cand=[]
        for s in subsets:
            d=prod(s);h=1
            while 2**h*d<=B+1:
                w=0
                while 2**h*5**w*d<=B+1:
                    p=2**h*5**w*d-1;w+=1
                    if p<=old or p==5:continue
                    counts['candidates']+=1
                    if prime(p):cand.append((p,s))
                h+=1
        assert len(set(p for p,s in cand))==len(cand)
        for p,s in sorted(cand):
            g=f*F(p+1,p)
            if g>=T:counts['above_target']+=1;continue
            Q=P|{p};k,l,_,_=complexity(Q)
            if k>K:counts['complexity_reject']+=1;continue
            maxlabel=max(maxlabel,p)
            visit(Q,g,(roots-set(s))|{p})
    try:
        visit(set(),F(1),set())
        return {'K':K,'target':str(T),'status':'CLOSED','delta':str(min_gap),'largest_retained_label':maxlabel,'counts':dict(counts)}
    except RuntimeError as err:return {'K':K,'target':str(T),'status':str(err),'counts':dict(counts)}

gaps=[gap_search(K,T) for K in range(3) for T in (F(5,4),F(3,2),F(2))]
print(json.dumps({'counts':dict(sorted(C.items())),'word_examples':examples,'gap_examples':gaps},indent=2,sort_keys=True))
