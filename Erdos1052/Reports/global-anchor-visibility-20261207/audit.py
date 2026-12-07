"""Exact finite certificates for the all-size anchor visibility theorem.
Two modes use distinct factorization, derivative evaluation and packing order.
No search over H2 exponents. Python standard library only.
"""
from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
import json,sys
B=2**16; J=20; R=2**J
ind='--independent' in sys.argv
if not ind:
    spf=list(range(R+2))
    for i in range(2,isqrt(R+1)+1):
        if spf[i]==i:
            for j in range(i*i,R+2,i):
                if spf[j]==j:spf[j]=i
    def factor(n):
        d={}
        while n>1:
            p=spf[n];d[p]=d.get(p,0)+1;n//=p
        return d
    def prime(n):return n>=2 and spf[n]==n
else:
    def factor(n):
        out={};d=2
        while d*d<=n:
            while n%d==0:out[d]=out.get(d,0)+1;n//=d
            d=3 if d==2 else d+2
        if n>1:out[n]=out.get(n,0)+1
        return out
    def prime(n):return n>=2 and len(factor(n))==1 and factor(n).get(n)==1

# All low intrinsic subtrees, no 3 or fixed five root tree.
D={};leaves=[]
for p in range(7,B+1,6):
    if p in (79,157,313) or not prime(p):continue
    fs=factor(p+1);cs=[q for q in fs if q not in (2,5)]
    if any(q not in D or fs[q]!=1 for q in cs):continue
    S={p};H=fs[2];C=F(0);f=F(p+1,p);mask=0
    for q in cs:
        T,h,z,_,_,fq,mq=D[q]
        if S&T:break
        S|=T;H+=h;C+=z;f*=fq;mask|=mq
    else:
        if not cs:mask=1<<len(leaves);leaves.append(p)
        z=C+(H+C)/p
        if ind:
            # Independently evaluate path products, not the recurrence.
            parent={q:v for v in S for q in factor(v+1) if q in S and q not in (2,5)}
            def path(v):
                r=F(1)
                while True:
                    r*=F(v+1,v)
                    if v==p:return r
                    v=parent[v]
            z2=sum((factor(v+1)[2]*(path(v)-1) for v in S),F(0));assert z2==z
            assert f==prod(F(v+1,v) for v in S)
        D[p]=(S,H,z,z-C,frozenset(cs),f,mask)

# Minimum possible integer (not necessarily prime) first high parent.
# An actual first high vertex is >= this; hence this is an upper envelope.
u={}
for p,t in D.items():
    m=max(2,(B+1)//p);m+=(2-m)%6
    while m*p-1<=B:m+=6
    if ind:
        m2=next(k for k in range(2,m+1,6) if k*p-1>B);assert m==m2
    r=m*p-1;u[p]=t[5]*F(r+1,r-1)

smooth=[]
for h in range(1,J+1):
    w=0
    while (ell:=2**h*5**w-1)<=R:
        if ell>=3 and ell!=5 and prime(ell):smooth.append((ell,h,w))
        w+=1
smooth.sort();assert len(smooth)==25
# Crude all-size 3-free derivative cap <3 (suffices for the high increment tail).
base_z=sum((F(2*(h+1),ell-1) for ell,h,w in smooth if ell!=3),F(0))
base_tail=F((J+2)**3+3*(J+2)**2+9*(J+2)+13,2**J)
assert base_z+base_tail<3
# High leaves <=R use exact elementary path cap; larger ones use log tail.
eta=F(J*J+6*J+11,2**J)
high=prod(F(ell+1,ell-1) for ell,h,w in smooth if ell>B)/(1-eta)
const=F(4,3)*F(320,313)*F(B+2,B)*high
lower=2/((1+F(1,2**64))*(1+F(1,5**41)))
allmask=(1<<len(leaves))-1

# DP over disjoint leaf masks. Both modes also allow a leaf to be absent.
def packing(rows,additive=False):
    # Primary compresses each exact mask. Independent keeps every row.
    if not ind:
        d={}
        for mask,val in rows:
            if mask not in d or val>d[mask]:d[mask]=val
        rows=list(d.items())
    bybit={1<<i:[] for i in range(len(leaves))}
    for mask,val in rows:
        for bit in bybit:
            if bit&mask:bybit[bit].append((mask,val))
    @lru_cache(None)
    def dp(mask):
        if not mask:return F(0 if additive else 1)
        bit=1<<(mask.bit_length()-1) if ind else mask&-mask
        best=dp(mask^bit)
        for sub,val in bybit[bit]:
            if sub&mask==sub:
                other=dp(mask^sub)
                cand=val+other if additive else val*other
                if cand>best:best=cand
        return best
    return dp

dp=packing([(t[6],u[p]) for p,t in D.items()]);Fmax=const*dp(allmask)
eligible={p:t for p,t in D.items() if const*u[p]*dp(allmask^t[6])>=lower}
mandatory=[ell for i,ell in enumerate(leaves) if const*dp(allmask^(1<<i))<lower]
assert mandatory==[7,19,31,127,199,499]
assert len(D)==318 and len(eligible)==64
intersection={}
for ell in mandatory:
    bit=1<<leaves.index(ell)
    intersection[str(ell)]=sorted(set.intersection(*(t[0] for t in eligible.values() if t[6]&bit)))
assert intersection=={'7':[7,13,103],'19':[19,37,73],'31':[31,61],'127':[127],'199':[199,397],'499':[499]}
# Derivative tail: for q in shell j, H_q<=j+2, C_q<3, delta_q<(j+5)/2^j.
# 25 paths up through shell 19, then <=(j+2)^2/4 paths per shell.
ztail=sum((F(25*(j+5),2**j) for j in range(16,20)),F(0))+F(2*J**3+24*J**2+102*J+168,4*2**J)
assert ztail==F(5813,262144)
# Exact omitted-label budgets for any subforest of the residual forest which
# is a union of descendant trees of true roots, or children of the 3-parent.
bans=[(),(7,),(19,),(31,),(19,31),(7,19,31)]
limits=[F(1536,1000),F(677,1000),F(1282,1000),F(1252,1000),F(999,1000),F(141,1000)]
res={}
for ban,lim in zip(bans,limits):
    d=packing([(t[6],t[2]) for t in eligible.values() if not set(ban)&t[0]],True)
    v=d(allmask)+ztail;assert v<lim
    res[','.join(map(str,ban))]={'exact_upper':str(v),'strict_rounded_upper':str(lim)}
# Removed path from the parent of 3 to its true root: C<6, H<=j+2,
# one vertex per shell, so sum increments <=sum_{j>=16}(j+8)/2^j.
assert base_z+base_tail+3<6
pdelta=F(50,B)
z7=D[103][2];z19=D[73][2];z31=D[61][2]
assert z7==F(87,103) and z19==F(18,73) and z31==F(16,61)
assert z7+min(z19,z31)>1
assert F(2,3)+z7+z19+z31>2
assert F(2,3)+z7>1
assert F(2,3)+max(limits[2:4])+pdelta<2
assert F(2,3)+limits[0]+pdelta<3
assert F(2,3)+z19+z31>1
assert F(2,3)+limits[1]+pdelta<2
assert F(2,3)+limits[5]+pdelta<1
assert D[103][0].isdisjoint(D[73][0]) and D[103][0].isdisjoint(D[61][0]) and D[73][0].isdisjoint(D[61][0])
assert Fmax<F(2005,1000)
assert Fmax/F(4,3)<lower
print(json.dumps(dict(B=B,J=J,local_trees=len(D),leaves=leaves,smooth_leaves=smooth,base_Z_cap=str(base_z+base_tail),high_leaf_cap=str(high),Fmax=str(Fmax),F_lower=str(lower),eligible=list(eligible),mandatory=mandatory,mandatory_subtrees=intersection,multi_leaf_roots=[p for p,t in eligible.items() if t[6].bit_count()>1],derivative_tail=str(ztail),derivative_budgets=res,root_increment=str(pdelta),status='PASS: exact finite certificate only; no H2 solutions searched'),sort_keys=True,indent=2))
