from itertools import combinations
from math import prod
from fractions import Fraction
from random import Random
import json
rng=Random(105220261209)

def fac(n):
    d=2; out={}
    while d*d<=n:
        while n%d==0:
            out[d]=out.get(d,0)+1;n//=d
        d+=1 if d==2 else 2
    if n>1:out[n]=out.get(n,0)+1
    return out

def val(n,b):
    assert n!=0
    n=abs(n);s=0
    while n%b==0:s+=1;n//=b
    return s

def subsets(items):
    for k in range(1,len(items)+1):yield from combinations(items,k)

def analyze(m,parent,b,C,tests,source=None,cuts=None):
    n=len(m); ch=[[] for _ in m]; roots=[]
    for v,p in enumerate(parent):
        if p<0: roots.append(v)
        else: ch[p].append(v)
    hs=[val(x,b) for x in m]
    desc=[];anc=[];labels=[]
    for v in range(n):
        desc.append({v}.union(*(desc[u] for u in ch[v])))
        labels.append(m[v]*prod(labels[u] for u in ch[v])-1)
        path=[];p=parent[v]
        while p>=0:path.append(p);p=parent[p]
        anc.append(set(path))
    assert min(labels,default=1)>0
    R=prod(labels[v] for v in roots)
    if source is not None:
        assert C*R==b**source+1
        assert sum(hs)<=source
        assert Fraction(prod(m),R)<2
    if cuts is None:cuts=subsets(range(n))
    for A in cuts:
        A=set(A)
        if any(anc[v]&A for v in A):continue
        U=set().union(*(desc[v] for v in A)); O=set(range(n))-U
        r=len(A); S=min(hs[v]+sum(hs[u] for u in anc[v]) for v in A)
        t=min(hs[v] for v in A)
        V={}
        for v in range(n):
            if v in A:V[v]=-1
            elif v in O:V[v]=m[v]*prod(V[u] for u in ch[v])-1
        RC=prod(V[v] for v in roots)
        assert (R-RC)%b**S==0
        assert (RC<0)==(r%2==1)
        assert abs(RC)<=2**r*prod(m[v] for v in O)
        tests['cut']+=1
        if C*RC==1:
            tests['unit_cut']+=1
            assert C==1 and r%2==0
            assert all(m[v]==2 and V[v]==1 for v in O)
            if b==2:
                expanded=1
                for J in subsets(sorted(A)):
                    Aanc=set().union(*(anc[v] for v in J))
                    expanded+=(-1)**len(J)*2**len(Aanc)*prod(labels[v]+1 for v in J)
                assert expanded==R
                U1=sum(2**(hs[v]+len(anc[v])-S)*((labels[v]+1)//2**hs[v]) for v in A)
                assert (R-1+2**S*U1)%2**(S+t)==0
                tests['unit_binary_expansion']+=1
                if source is not None:
                    assert S+t<=source
                    assert U1%2**t==0
                    assert t<sum(((labels[v]+1)//2**hs[v]).bit_count() for v in A)
        if source is not None:
            tests['actual_cut']+=1
            if C*RC!=1:
                assert b**S<=abs(C*RC-1)
                assert b**S*prod(m[v] for v in U) < b**(source+r+3)
            assert t+sum(hs[v] for v in A)<=source+r+3
            rem=source-sum(hs[v] for v in A)
            assert source+2<=2**r*(rem+r+2)

def random_forest(n):
    return [rng.choice([-1]+list(range(v+1,n))) for v in range(n)]

counts={k:0 for k in ['cut','unit_cut','unit_binary_expansion','actual_cut','known_sources','carry','recurrence']}
for i in range(400):
    n=rng.randrange(1,11); b=rng.choice([2,5]); p=random_forest(n)
    m=[2**rng.randrange(1,6)*5**rng.randrange(0,4) for _ in range(n)]
    analyze(m,p,b,rng.choice([1,2,5]),counts)
# Force unit-cut cases: even number of cut children, all visible multipliers 2.
for i in range(250):
    r=2*rng.randrange(1,5); depth=rng.randrange(0,5)
    m=[2**rng.randrange(1,12)*5**rng.randrange(0,5) for _ in range(r)]
    p=[r]*r if depth else [-1]*r
    if depth:
        m += [2]*depth;p += list(range(r+1,r+depth))+[-1]
    analyze(m,p,2,1,counts,cuts=[tuple(range(r))])
# Actual source forests of known UPNs, with all repeated odd hubs plus 2.
# Include 5 as a hub in 60 and 87360 (e=1), so those also test the two-source setup.
for n in [6,60,90,87360,146361946186458562560000]:
    f=fac(n); assert prod(p**k+1 for p,k in f.items())==2*n
    hubs={2}|{p for p,k in f.items() if k>=2}
    if 5 in f:hubs.add(5)
    for b in sorted(hubs):
        N=f[b]; s=b**N+1; fs=fac(s); Rroots=[p for p in fs if p not in hubs]
        assert all(fs[p]==1 for p in Rroots)
        C=prod(p**k for p,k in fs.items() if p in hubs)
        m=[];parent=[];vs=[]
        def tree(p):
            fp=fac(p+1);children=[tree(q) for q in fp if q not in hubs]
            assert all(fp[q]==1 for q in fp if q not in hubs)
            v=len(m);m.append(prod(q**k for q,k in fp.items() if q in hubs));parent.append(-1);vs.append(p)
            for u in children:parent[u]=v
            return v
        for p in Rroots:tree(p)
        assert len(vs)==len(set(vs))
        if sum(val(x,b) for x in m)>N:continue
        assert len(m)<20
        analyze(m,parent,b,C,counts,source=N);counts['known_sources']+=1
for _ in range(10000):
    pairs=[(rng.randrange(30),rng.randrange(1,10000,2)) for _ in range(rng.randrange(1,15))]
    k=min(j for j,u in pairs); S=sum(2**(j-k)*u for j,u in pairs)
    assert val(S,2)<sum(u.bit_count() for j,u in pairs)
    counts['carry']+=1
for r in range(1,7):
    for last in range(15):
        R=last
        for k in range(r,0,-1):R=2*R+k+3
        assert R+2==2**r*(last+r+2)
        counts['recurrence']+=1
print(json.dumps(counts,sort_keys=True))
