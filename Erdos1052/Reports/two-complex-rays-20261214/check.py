"""Exact small arithmetic regressions; not a search for new UPN or a proof of the infinite claims."""
from fractions import Fraction as F
from math import isqrt, prod, gcd
from itertools import product
from collections import Counter
import json

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def fac(n):
    out={};d=2
    while d*d<=n:
        while n%d==0:out[d]=out.get(d,0)+1;n//=d
        d+=1
    if n>1:out[n]=1
    return out
ps=[p for p in range(3,102,2) if prime(p)]
C=prod((F(p*p+1,p*p) for p in ps),start=F(1))*F(202,201)
assert C<F(11,9)
cb=F(11,9)
for x,y in [(cb,F(32,17)),(F(3,2)*cb,F(32,17)),(F(8,5)*cb/F(10,9),F(32,17)),(F(16,9)*cb/F(10,9)/F(26,25),F(32,17)),(F(3,2)*cb/F(26,25),F(16,9)),(F(4,3)*cb,F(16,9)),(F(6,5)*F(10,9)**2,F(8,5))]: assert x<y
nperm=0
for r in [3,5,7,11,13,17]:
    for d in range(1,4):
        for word in product(range(1,r),repeat=d):
            x=0
            for j in range(1,r+1):
                for m in word:x=(m*x-1)%r
                if x==0:break
            assert x==0 and j<=r;nperm+=1
# Repeat-power tails: deterministic synthetic prime powers, distinct bases.
pr=[p for p in range(3,150,2) if prime(p)]
ntail=0
for s in range(16):
    vals=[p**(2+(i+s)%5) for i,p in enumerate(pr) if (i+2*s)%7!=0]
    for G in range(4,501,7):
        tail=sum((F(1,t) for t in vals if t>G),F(0))
        assert G*tail*tail<=9;ntail+=1
# Macro-band capacity and disjoint marks, finite controls only.
nmacro=0
for J in range(5):
    for D in range(1,5):
        for B in range(3,25):
            assert J*D*B+1>sum(D*B for _ in range(J));nmacro+=1
            for T in range(1,6):
                for marks in range(J+1):
                    assert J+T-marks>=T;nmacro+=1
# Known complete UPN and actual forest paths; trial division only.
known=[6,60,90,87360,146361946186458562560000]
leaves=[];rows=0
for n in known:
    f=fac(n);assert prod(p**e+1 for p,e in f.items())==2*n
    P={p for p,e in f.items() if p!=2 and e==1};children={p:sorted(q for q in P if (p+1)%q==0) for p in P}
    parent={}
    for p,cs in children.items():
        if cs:
            q=cs[0];assert q not in parent;parent[q]=p
    L=[p for p in P if not children[p]];leaves.append(len(L));seen=set()
    for leaf in L:
        path=[leaf];p=leaf
        while p in parent:p=parent[p];path.append(p)
        for i,r in enumerate(path):
            for j in range(i,len(path)):
                word=[(path[t]+1)//path[t-1] for t in range(i+1,j+1)]
                assert all(m%r for m in word)
                for d in range(1,4):
                    if all(word[t]%r==word[t-d]%r for t in range(d,len(word))):assert j-i+1<=d*r
                    rows+=1
        assert not(seen&set(path));seen.update(path)
    assert seen==P
assert leaves==[1,1,1,2,4]
# Exact small a equations (independent divisor-pair verification).
sol1=[];sol2=[]
for q in [3,9,27,81]:
    for t in range(3,43,2):
        if gcd(q,t)==1 and (q-3)*(t-3)==12:sol1.append((q,t))
for q in [5,25,125]:
    for t in range(3,43,2):
        if gcd(q,t)==1 and (3*q-5)*(3*t-5)==40:sol2.append((q,t))
assert sol1==[(9,5)] and sol2==[(5,3)]
# A few exact instances of credited strict-below gap algorithm.
def gap(T):
    d=(T-1)/2;todo=[];nodes=0
    for p in range(3,int(1+4/(T-1))+1,2):
        f=F(p+1,p)
        if f<T and prime(p):todo.append((p,f))
    while todo:
        p,f=todo.pop();nodes+=1;g=T-f;d=min(d,g/2)
        for m in range(2,(int(1+4*f/g)+1)//p+1,2):
            q=m*p-1;nf=f*F(q+1,q)
            if nf<T and prime(q):todo.append((q,nf))
    return str(d),nodes
G=[gap(t) for t in [F(2),F(3,2),F(8,5),F(16,9),F(5,4),F(7,5),F(12,7),F(10,9),F(4,3)]]
print(json.dumps(dict(affine=nperm,tail=ntail,macro=nmacro,known=len(known),actual_rows=rows,leaves=leaves,constant_inequalities=8,small_a_pairs=[sol1,sol2],gap=G),sort_keys=True,separators=(',',':')))
