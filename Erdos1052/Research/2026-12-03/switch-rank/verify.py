#!/usr/bin/env python3
"""Independent checks of all set partitions and exact certificates; no LP solver."""
import json
from itertools import product
from fractions import Fraction as F
from math import isqrt,prod

# Represent the monomials by their strings, independent of the generator's matrix.
terms=('mz','mw','x','y','mzy','mwy','xz','yz')
positive={0,3,4,7}
# In a valid tuple each listed block has strict sign. See proof for derivations.
strict={frozenset(b) for b in [(0,1),(2,3),(4,5),(6,7),(0,5),(0,6),(0,1,2),(0,1,3),(2,7),(5,6,7),(0,1,2,3)]}

def partition_keys(n):
    # All restricted growth strings, not recursion over subsets of a block.
    states=[(0,)]
    for _ in range(n-1):states=[a+(k,) for a in states for k in range(max(a)+2)]
    for s in states:
        groups=tuple(tuple(i for i,c in enumerate(s) if c==k) for k in range(max(s)+1))
        if all(set(b)&positive and set(b)-positive for b in groups):yield groups

rows=json.load(open('certificate.json'))
seen=set();nf=ny=0;rowchecks=0
for item in rows:
    P=tuple(tuple(b) for b in item['partition']);assert P not in seen;seen.add(P)
    # For each block equate log scale of each term to that of first term.
    E=[];rhs=[]
    for block in P:
        for k in block[1:]:
            a=[terms[k].count(c)-terms[block[0]].count(c) for c in 'xyzwm']
            E += [a,[-v for v in a]];rhs += [0,0]
    for j in range(4):E.append([int(i==j) for i in range(5)]);rhs.append(-1)
    if item['kind']=='farkas':
        c=item['combination'];assert len(c)==len(E) and all(type(z)==int and z>=0 for z in c)
        assert sum(z*b for z,b in zip(c,rhs))<0
        for j in range(5):assert sum(z*a[j] for z,a in zip(c,E))==0;rowchecks+=1
        nf+=1
    else:
        d=item['shrink_witness'];assert len(d)==5 and all(type(z)==int for z in d)
        assert max(d[:4])<=-1
        for b in P:
            a=[sum(d['xyzwm'.index(c)] for c in terms[k]) for k in b];assert len(set(a))==1
        assert any(frozenset(b) in strict for b in P) or ((0,2) in P and (1,3) in P)
        ny+=1
expected=set(partition_keys(8));assert expected==seen and (nf,ny)==(322,17)

# Direct arithmetic independent of how the forest controls were generated.
def fac(n):
    d=2;out={}
    while d*d<=n:
        while n%d==0:out[d]=out.get(d,0)+1;n//=d
        d+=1 if d==2 else 2
    if n>1:out[n]=out.get(n,0)+1
    return out

def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def rank(rows):
    d=[list(map(F,row)) for row in rows if any(row)]
    if not d:return 0
    r=0
    for j in range(len(d[0])):
        k=next((i for i in range(r,len(d)) if d[i][j]),None)
        if k is None:continue
        d[r],d[k]=d[k],d[r];v=d[r][j];d[r]=[a/v for a in d[r]]
        for i in range(r+1,len(d)):
            v=d[i][j];d[i]=[a-v*b for a,b in zip(d[i],d[r])]
        r+=1
        if r==len(d):break
    return r

forests=vertices=leaves=switches=branches=returns=0
for item in json.load(open('forest_controls.json')):
    if not item['genuine']:continue
    data=item['vertices'];pvals=[v[0] for v in data]
    roots=set();N=1;f=F(1);g=[F(1)];marks=set();previous_unary=False;previous_p=1;active={};last={};local_L=local_S=local_B=0;run_count=0
    for j,(p,m,ch) in enumerate(data,1):
        assert p>previous_p and prime(p) and p not in (2,5)
        assert p+1==m*prod(ch) and set(ch)<=roots and len(set(ch))==len(ch)
        assert set(fac(m))<={2,5} and m%2==0
        unary=len(ch)==1
        sw=previous_unary and unary and ch[0]!=previous_p
        if not ch:marks.update((j-1,j));local_L+=1
        elif len(ch)>1:local_B+=1
        if sw:marks.update((j-2,j-1,j));local_S+=1
        if unary and (not previous_unary or sw):run_count+=1
        roots-=set(ch);roots.add(p);N*=m;f*=F(p+1,p)
        assert f==F(N,prod(roots));g.append(2/f-1)
        if not unary:active={q:q for q in roots};last={}
        else:
            path=active.pop(ch[0],ch[0]);active[p]=path
            if path in last:
                k,q=last[path];x,y,z,w=g[k-1],g[k],g[j-1],g[j]
                assert m*(z-w)*(1+y)==(x-y)*(1+z)
                if j>k+1:
                    assert x>y>z>w>0 or not f<2
                    returns+=1
            last[path]=(j,p)
        previous_unary=unary;previous_p=p
    if not f<2:continue
    assert local_B<=local_L-1
    assert run_count<=local_S+2*local_L
    assert len(marks)<=2*local_L+3*local_S
    forests+=1;vertices+=len(data);leaves+=local_L;switches+=local_S;branches+=local_B

# Genuine complete forest of two pure leaves. Count support vs rank outside 2,5.
vs=[6,2*7*127-8*128]
fs=[{p:e for p,e in fac(v).items() if p not in (2,5)} for v in vs];ps=sorted(set().union(*fs));r=rank([[f.get(p,0) for p in ps] for f in fs]);assert (len(ps),r)==(3,2)
print(json.dumps({'status':'INDEPENDENT_PARTITION_AND_FOREST_CHECKS_ACCEPTED','partitions':len(seen),'farkas':nf,'impossible_zero':ny,'farkas_coordinate_checks':rowchecks,'genuine_forests_below_2':forests,'vertices':vertices,'leaves':leaves,'switches':switches,'branches':branches,'separated_returns_checked':returns,'rank_example':{'primes':ps,'residuals':vs,'rank':r}},indent=2))
