from functools import lru_cache
from fractions import Fraction as F
from itertools import product
from math import prod
import json
import sympy as sp

@lru_cache(None)
def tree(p):
    factors=sp.factorint(p+1)
    h=int(factors.pop(2,0)); w=int(factors.pop(5,0))
    if any(e!=1 for e in factors.values()): raise ValueError('ordinary square')
    return p,h,w,tuple(tree(int(r)) for r in sorted(factors))

def nodes(t):
    yield t
    for c in t[3]: yield from nodes(c)

def admissible(ts):
    ps=[u[0] for t in ts for u in nodes(t)]
    return len(ps)==len(set(ps)) and prod((F(p+1,p) for p in ps),start=F(1))<2

@lru_cache(None)
def charges(t,b):
    p,h,w,ch=t
    a,c=(h,w) if b==2 else (w,h)
    return a+sum(charges(u,b)[0] for u in ch),c+sum(charges(u,b)[1] for u in ch)

def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out

def poly(t,b):
    p,h,w,ch=t; h,w=(h,w) if b==2 else (w,h)
    a=[(7-b)**w]
    for u in ch:a=mul(a,poly(u,b))
    a=[0]*h+a;a[0]-=1
    return a

def forest_poly(ts,b):
    a=[1]
    for t in ts:a=mul(a,poly(t,b))
    return a

def evaluate(a,x):
    y=0
    for c in reversed(a):y=y*x+c
    return y

@lru_cache(None)
def cuts(t,b):
    # Entries (own omitted, cross omitted, sign). Root cut or cuts of children.
    H,W=charges(t,b)
    out=[(H,W,-1)]
    for choice in product(*(cuts(c,b) for c in t[3])):
        out.append((sum(x[0] for x in choice),sum(x[1] for x in choice),prod(x[2] for x in choice)))
    return tuple(out)

def all_cuts(ts,b):
    return [(sum(x[0] for x in choice),sum(x[1] for x in choice),prod(x[2] for x in choice)) for choice in product(*(cuts(t,b) for t in ts))]

def first_charged(t,b):
    p,h,w,ch=t; cross=w if b==2 else h
    if cross:return charges(t,b)[0]
    return sum(first_charged(c,b) for c in ch)

def norm(a,z):return sum((abs(c)*z**i for i,c in enumerate(a)),F(0))

C=dict(local_trees=0,local_polynomials=0,antichain_expansions=0,weighted_norm_checks=0,subtree_sum_checks=0,cross_cut_minima=0,packets=0,cofactor_subsets=0,gap_checks=0,protected_c1_gaps=0,zero_carry_gaps=0,c1_nonzero_unprotected_gaps=0,full_support_checks=0,known_E=0)
examples=[]

def check_norm(ts,b):
    H=sum(charges(t,b)[0] for t in ts);W=sum(charges(t,b)[1] for t in ts);gamma=7-b
    P=forest_poly(ts,b); assert len(P)==H+1 and P[0]!=0 and P[-1]>0
    assert evaluate(P,b)==prod(t[0] for t in ts)
    ac=all_cuts(ts,b);r=[0]*(H+1)
    for a,c,sgn in ac:r[a]+=sgn*gamma**(W-c)
    assert r==P[::-1];C['antichain_expansions']+=1
    if W:
        assert min(a for a,c,_ in ac if c==W)==sum(first_charged(t,b) for t in ts)
        C['cross_cut_minima']+=1
    vs=[u for t in ts for u in nodes(t)]
    for m in (2,3,5,8,13):
        z=F(m-1,m)
        weights=[z**h*F(1,gamma**w) for h,w in (charges(t,b) for t in vs)]
        bound=F(5,4)*z/(1-z)**2 if b==2 else 2/(1-z)
        assert sum(weights,F(0))<=bound;C['subtree_sum_checks']+=1
        assert norm(r,z)/gamma**W<=prod((1+w for w in weights),start=F(1));C['weighted_norm_checks']+=1
    C['local_polynomials']+=1
    return P,H,W

for p0 in sp.primerange(3,2500):
    p=int(p0)
    if p==5:continue
    try:t=tree(p)
    except ValueError:continue
    if not admissible((t,)):continue
    C['local_trees']+=1
    for b in (2,5):check_norm((t,),b)

def packet(b,n,m=0):
    Q=b**n+1
    if m:assert n%m==0 and n//m%2==1;Q//=b**m+1
    gamma=7-b;fs=sp.factorint(Q);c=gamma**int(fs.pop(gamma,0))
    if any(e!=1 for e in fs.values()):return None
    try:ts=tuple(tree(int(p)) for p in sorted(fs))
    except ValueError:return None
    if not admissible(ts):return None
    return Q,c,ts

def verify_packet(b,n,m,Q,c,ts):
    C['packets']+=1
    for mask in range(1<<len(ts)):
        js=tuple(t for i,t in enumerate(ts) if mask>>i&1)
        co=Q//prod(t[0] for t in js)
        P,H,W=check_norm(js,b);gamma=7-b
        B=mul(P,[1]+[0]*(m-1)+[1]) if m else P
        L=H+m;D=n-L
        assert evaluate(B,b)*co==b**n+1
        if co==1 and W==0:continue
        assert D>0 and co*gamma**W<3*b**D
        C['cofactor_subsets']+=1
        rev=B[::-1];support=[i for i,x in enumerate(rev) if x];assert support[0]==0 and support[-1]==L
        cross=sum(first_charged(t,b) for t in js)
        protected=co>1 or W>0
        for u,v in zip(support,support[1:]):
            gap=v-u;J=co*sum(rev[i]*b**(L-i) for i in range(v,L+1))
            assert (J-1)%b**(L-u)==0
            if co==1 and W>0 and u<cross:
                assert all(x%gamma==0 for x in rev[:u+1]);assert J!=1;C['protected_c1_gaps']+=1
            if J==1:
                assert co==1 and (W==0 or u>=cross);C['zero_carry_gaps']+=1;continue
            if co==1 and u>=cross:C['c1_nonzero_unprotected_gaps']+=1
            assert abs(J)>=b**(L-u)-1
            if gap>D:
                if b==5:assert (gap-D)**2<=100*(u+D+1)
                else:assert (gap-D)**3<=60**3*(u+D+1)**2
            C['gap_checks']+=1
        if co>1:
            s=len(support)-1
            if L>s*D:
                if b==5:assert (L-s*D)**2<=100*s*s*n
                else:assert (L-s*D)**3<=60**3*s**3*n*n
            C['full_support_checks']+=1
        if len(examples)<8 and L>0 and co>1:
            examples.append(dict(beta=b,n=n,m=m,C=co,H=H,W=W,D=D,support=support))

for b in (2,5):
    for n in range(1,25 if b==2 else 16):
        for m in [0]+[d for d in range(1,n) if n%d==0 and n//d%2==1]:
            q=packet(b,n,m)
            if q:verify_packet(b,n,m,*q)
for a,e,N in [(2,1,60),(6,1,87360),(18,4,146361946186458562560000)]:
    q2=packet(2,a);q5=packet(5,e)
    assert q2 and q5
    ps=[u[0] for t in q2[2]+q5[2] for u in nodes(t)]
    assert len(set(ps))==len(ps) and 2**a*5**e*prod(ps)==N
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in ps)==2*N
    C['known_E']+=1
print(json.dumps(dict(counts=C,examples=examples),sort_keys=True,indent=2))
