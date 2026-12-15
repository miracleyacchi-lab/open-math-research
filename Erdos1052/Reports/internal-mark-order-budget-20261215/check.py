"""Exact arithmetic controls for affine divisor and arbitrary internal-mark budget."""
from math import gcd, isqrt
import random
import sympy as sp
from fractions import Fraction
print("SymPy",sp.__version__)
def lemma(B,N,w,K,D,r):
    assert r==K*B**w-D and (B**N+1)%r==0
    k,t=divmod(N,w)
    assert (D**k*B**t+K**k)%r==0
    assert (D**(k+1)+K**(k+1)*B**(w-t))%r==0
    if B==5:
        assert 2*w<=N
        assert B**(w*w)*(B-1)**N < (2*B*K*D)**N
    else:
        assert N>=3 and w<N and 2*w<=N+1
        assert 2**(w*w) < (16*K*K)**N
# Exhaustive small coefficient divisibility, including composite controls.
count={2:0,5:0}; hits={2:0,5:0}
for B in (2,5):
    powers=[B**n+1 for n in range(45)]
    for K in range(2,41):
        for D in range(1,K if B==5 else 2*K):
            for w in range(1,11):
                r=K*B**w-D
                if r<=1:continue
                for N in range(1 if B==5 else 3,len(powers)):
                    count[B]+=1
                    if powers[N]%r==0:
                        lemma(B,N,w,K,D,r); hits[B]+=1
print("affine divisibility controls",count,"hits",hits)
# Independent power-residue recurrence on the same hit universe gives counts.
ind={2:0,5:0}
for B in (2,5):
    for K in range(2,41):
        for D in range(1,K if B==5 else 2*K):
            for w in range(1,11):
                r=K*B**w-D
                if r<=1:continue
                x=1
                for N in range(1,45):
                    x=x*B%r
                    if (B==5 or N>=3) and x==r-1:ind[B]+=1
assert ind==hits
print("independent modular recurrence",ind)

# Genuine local prime trees (not global UPN solutions); use complete
# disjoint closures and exact path products.
LIMIT=100000
spf=list(range(LIMIT+2))
for p in range(2,isqrt(LIMIT+1)+1):
    if spf[p]==p:
        for j in range(p*p,LIMIT+2,p):
            if spf[j]==j:spf[j]=p
def fac(n):
    d={}
    while n>1:
        p=spf[n];d[p]=d.get(p,0)+1;n//=p
    return d
T={}; data={}
for p in range(7,LIMIT+1,6):
    if spf[p]!=p:continue
    f=fac(p+1);h=f.pop(2);w=f.pop(5,0)
    if any(e!=1 or q not in T for q,e in f.items()):continue
    seen={p};H=h;W=w;good=True
    for q in f:
        ids,Q,U=T[q]
        if ids&seen:good=False;break
        seen|=ids;H+=Q;W+=U
    if good:T[p]=(seen,H,W);data[p]=(h,w,tuple(sorted(f)))
stats={2:[0,0,0,0],5:[0,0,0,0]}
# stats: roots, marked vertices, internal marks, pure-leaf marks
aggregate={}
def walk(root,p,A,C,B,N,H,W):
    h,w,children=data[p]
    J=1
    for q in children:J*=q
    if B==5:u=w;K=A*2**h*J
    else:u=h;K=A*5**w*J
    D=A+C
    assert A*p-C==root and 0<=C<A
    if u:
        lemma(B,N,u,K,D,root)
        budget=2**H*5**(W-u) if B==5 else 2**(H-u)*5**W
        assert K<=budget
        stats[B][1]+=1
        stats[B][2]+=p!=root
        stats[B][3]+=not children and w==0
    ret=[]
    if u:ret.append((u,K,D,p))
    for q in children:
        mult=2**h*5**w*(J//q)
        ret.extend(walk(root,q,A*mult,C+A,B,N,H,W))
    return ret
for r,(ids,H,W) in T.items():
    for B in (2,5):
        order=int(sp.n_order(B,r))
        if order%2:continue
        N=order//2
        if B==2 and (N<3 or N%2==0):continue
        stats[B][0]+=1
        v=walk(r,r,1,0,B,N,H,W)
        if v:
            u,K,D,p=max(v)
            aggregate[(B,r)]=(N,H,W,u,K,D,p,ids)
print("locally admissible trees",len(T),"root/path checks",stats)

# Pool disjoint genuine local trees, checking aggregate logs as products
# only (not implying any common source exponent or an actual solution).
rng=random.Random(1052)
pooled={2:0,5:0}; maxmarks={2:0,5:0}
for B in (2,5):
    v=[z for (b,r),z in aggregate.items() if b==B]
    for _ in range(1000):
        ids=set();chosen=[]
        for z in rng.sample(v,min(30,len(v))):
            if not (ids&z[-1]):
                ids|=z[-1];chosen.append(z)
        if not chosen:continue
        H=sum(z[1] for z in chosen); W=sum(z[2] for z in chosen)
        U=sum(z[3] for z in chosen); R=len(chosen)
        Kprod=1
        for z in chosen:Kprod*=z[4]
        assert Kprod <= (2**H*5**(W-U) if B==5 else 2**(H-U)*5**W)
        # Weighted Cauchy proof exact, and aggregate (4) checked above.
        s=sum((Fraction(z[3]**2,z[0]) for z in chosen),Fraction())
        assert U*U <= s*sum(z[0] for z in chosen)
        pooled[B]+=1;maxmarks[B]=max(maxmarks[B],R)
print("disjoint-mark controls",pooled,"maximum marks",maxmarks)
print("ALL CHECKS PASS")
