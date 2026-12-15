from math import isqrt, prod
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
import random
import sympy as sp
Tvar=sp.Symbol('T')
print('SymPy',sp.__version__)
LIMIT=100000
spf=list(range(LIMIT+2))
for p in range(2,isqrt(LIMIT+1)+1):
    if spf[p]==p:
        for j in range(p*p,LIMIT+2,p):
            if spf[j]==j:spf[j]=p
@lru_cache(None)
def fac(n):
    if n>LIMIT+1:return {int(p):int(k) for p,k in sp.factorint(n).items()}
    out={}
    while n>1:
        p=spf[n];out[p]=out.get(p,0)+1;n//=p
    return out
data={}; trees={}
for p in range(7,LIMIT+1,6):
    if spf[p]!=p:continue
    f=fac(p+1).copy();h=f.pop(2);w=f.pop(5,0)
    if any(k!=1 or s not in trees for s,k in f.items()):continue
    ids={p};H=h;W=w;good=True
    for s in f:
        a,b,c=trees[s]
        if a&ids:good=False;break
        ids|=a;H+=b;W+=c
    if good:
        trees[p]=(ids,H,W);data[p]=(h,w,tuple(sorted(f)))

def polynomial(root,B,g,rows):
    marked=[]
    def walk(v):
        h,w,ch=rows[v]
        if B==5:
            d,rho=divmod(w,g);c=2**h*5**rho
        else:
            d,rho=divmod(h-1,g);c=2**(rho+1)*5**w
        if d:marked.append(v)
        vals=[walk(s) for s in ch]
        return (sp.Poly(c*Tvar**d,Tvar)*prod(P for P,C,D in vals)-1,
                c*prod(C for P,C,D in vals),
                d+sum(D for P,C,D in vals))
    P,C,D=walk(root)
    return P,C,D,marked

counts=Counter()
for r,(ids,H,W) in trees.items():
    Ftree=prod(F(p+1,p) for p in ids)
    if Ftree>=2:continue
    for B in (2,5):
        order=int(sp.n_order(B,r))
        if order%2:continue
        N=order//2
        if B==2 and (N<3 or N%2==0):continue
        maxg=max(data[v][1] if B==5 else data[v][0]-1 for v in ids)
        for g in range(1,maxg+1):
            P,C,D,marked=polynomial(r,B,g,data)
            if not D:continue
            counts[(B,'profiles')]+=1
            counts[(B,'multiple marks')]+=len(marked)>1
            counts[(B,'internal marks')]+=any(v!=r for v in marked)
            assert P.degree()==D and 1<=P.LC()<=C
            assert P.eval(1)>=1 and P.eval(B**g)==r and P.is_irreducible
            assert F(r)*Ftree==C*B**(D*g) and D*g<=N
            k,t=divmod(N,g)
            if N>900:continue
            if 2*t<=g:
                Q=sp.Poly(B**t*Tvar**k+1,Tvar);s=t
            else:
                Q=sp.Poly(Tvar**(k+1)+B**(g-t),Tvar);s=g-t
            assert Q.eval(B**g)%r==0 and sp.gcd(P,Q).degree()==0
            res=abs(int(P.resultant(Q)))
            assert res>0 and res%r==0
            assert r<=res<=C**Q.degree()*2**D*B**(s*D)
            assert B**(D*(g-s))<=C**(Q.degree()-1)*2**D*Ftree
            counts[(B,'exact resultants')]+=1
            counts[(B,'exact multiple marks')]+=len(marked)>1
            counts[(B,'exact complement')]+=2*t>g
print('locally admissible trees',len(trees))
for B in (2,5):
    print('polynomial controls',B,{k[1]:v for k,v in sorted(counts.items()) if k[0]==B})

def cut(roots,rows,B,g):
    exposed=set();boundary=set()
    def walk(p):
        h,w,ch=rows[p]
        if (w if B==5 else h)>=g:
            boundary.add(p);return -1
        exposed.add(p)
        return 2**h*5**w*prod(walk(s) for s in ch)-1
    C=prod(walk(r) for r in roots)
    H=sum(rows[p][0] for p in exposed);W=sum(rows[p][1] for p in exposed)
    assert abs(C)>=1 and abs(C)<=3**H*5**W
    assert (C-prod(roots))%B**g==0
    return C,H,W,boundary

# Source-blind controls on disjoint, actual prime-label trees.
rng=random.Random(1052)
poolstats=Counter()
for _ in range(1200):
    roots=[];ids=set()
    for r in rng.sample(list(trees),20):
        if ids.isdisjoint(trees[r][0]):
            roots.append(r);ids|=trees[r][0]
    for B in (2,5):
        u=lambda p:data[p][1] if B==5 else data[p][0]
        for g in range(1,max(map(u,ids))+1):
            C,H,W,bdry=cut(roots,data,B,g)
            assert bdry
            assert H<=sum(data[p][0] for p in ids if u(p)<g)
            assert W<=sum(data[p][1] for p in ids if u(p)<g)
            poolstats[(B,'cuts')]+=1
            poolstats[(B,'multiple frontier vertices')]+=len(bdry)>1
print('disjoint source-blind cuts',sorted(poolstats.items()))

# Full individual source identities; these are local controls, NOT H2 solutions.
def source(B,Z,clean=True):
    k=2 if B==5 else 3
    num=B**Z+1
    if num%k:return None
    facs=fac(num//k)
    if any(p in (2,5) or (clean and p%3!=1) or m!=1 for p,m in facs.items()):return None
    roots=tuple(sorted(facs));seen=set(roots);rows={};todo=list(roots)
    while todo:
        p=todo.pop()
        f=fac(p+1).copy();h=f.pop(2);w=f.pop(5,0)
        if any(q in seen or (clean and q%3!=1) or m!=1 for q,m in f.items()):return None
        rows[p]=(h,w,tuple(sorted(f)));seen.update(f);todo.extend(f)
    if prod(F(p+1,p) for p in rows)>=2:return None
    return roots,rows

source_stats=Counter()
for B,maxZ in ((2,39),(5,24)):
    for Z in range(1,maxZ+1):
        if B==2 and Z%2!=1:continue
        if B==5 and Z%2!=0:continue
        d=source(B,Z)
        if d is None:continue
        roots,rows=d
        source_stats[(B,'sources')]+=1
        k=2 if B==5 else 3
        assert k*prod(roots)==B**Z+1
        Htot=sum(h for h,w,ch in rows.values())
        Wtot=sum(w for h,w,ch in rows.values())
        us=[w if B==5 else h for h,w,ch in rows.values()]
        for g in range(1,max(us,default=0)+1):
            C,H,W,bdry=cut(roots,rows,B,g)
            assert bdry and g<=Z
            assert (k*C-1)%B**g==0 and k*C!=1
            if B==5:
                assert 5**g<3**(H+1)*5**W
                assert 5**g<3**(Htot+1)*5**sum(x for x in us if x<g)
            else:
                assert 2**g<=4*3**H*5**W
            source_stats[(B,'thresholds')]+=1
        if B==5:
            ctr=Counter(w for w in us if w);S=0;L=0
            while 5**(L+1)<=3**(Htot+1):L+=1
            for b,m in sorted(ctr.items()):
                assert b<=L+S;S+=m*b
            assert S==Wtot
            assert S<=L*(prod(1+m for m in ctr.values())-1)<=L*(2**Htot-1)
        else:
            # Exact integer check of each grouped recurrence, no floating logs.
            S=0
            for b,m in sorted(Counter(us).items()):
                assert 2**b<=4*3**S*5**Wtot;S+=m*b
            assert S==Htot
print('full clean individual source controls',sorted(source_stats.items()))
extra=Counter()
for B,maxZ in ((2,39),(5,24)):
    for Z in range(1,maxZ+1):
        if B==2 and Z%2!=1:continue
        d=source(B,Z,clean=False)
        if d is None:continue
        roots,rows=d
        k=2 if B==5 else 3
        us=[w if B==5 else h for h,w,ch in rows.values()]
        for g in range(1,max(us,default=0)+1):
            C,H,W,bdry=cut(roots,rows,B,g)
            assert bdry and (k*C-1)%B**g==0
            assert abs(k*C-1)>0
            if B==5:assert 5**g<3**(H+1)*5**W
            else:assert 2**g<=4*3**H*5**W
            extra[B]+=1
print('additional nonclean source threshold controls',sorted(extra.items()))

# Independent grouped bound arithmetic, arbitrary m and multiplicities.
for _ in range(3000):
    L=rng.randint(1,100);S=0;ms=[]
    for _ in range(rng.randrange(1,12)):
        m=rng.randrange(1,15);b=rng.randint(1,L+S)
        S+=m*b;ms.append(m)
    assert S<=L*(prod(1+m for m in ms)-1)<=L*(2**sum(ms)-1)
print('grouped recurrence controls',3000)
print('ALL CHECKS PASS')
