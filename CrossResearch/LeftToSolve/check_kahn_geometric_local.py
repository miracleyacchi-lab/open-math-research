#!/usr/bin/env python3
"""Exact regression for residue extraction, arrangement rank bounds and local quotient kernels.
Finite tests do not verify the geometric cohomology argument or the conjecture.
"""
from itertools import combinations, product
from math import comb
from random import Random
from functools import lru_cache


def rref(rows,p,n=None):
    B={}
    for row in rows:
        row=[x%p for x in row]
        for j,b in sorted(B.items()):
            if row[j]:
                a=row[j]; row=[(x-a*y)%p for x,y in zip(row,b)]
        j=next((i for i,x in enumerate(row) if x),None)
        if j is None:continue
        a=pow(row[j],-1,p);row=[a*x%p for x in row]
        for i,b in list(B.items()):
            if b[j]:
                a=b[j];B[i]=[(x-a*y)%p for x,y in zip(b,row)]
        B[j]=row
    return tuple(tuple(b) for _,b in sorted(B.items()))

def rank(rows,p):return len(rref(rows,p))

def in_span(B,row,p):
    row=[x%p for x in row]
    for b in B:
        j=next(i for i,x in enumerate(b) if x)
        if row[j]:
            a=row[j];row=[(x-a*y)%p for x,y in zip(row,b)]
    return not any(row)

def inverse(A,p):
    n=len(A); B=rref([list(r)+[int(i==j) for j in range(n)] for i,r in enumerate(A)],p)
    return tuple(b[n:] for b in B)

@lru_cache(None)
def bounded(n,d):
    if n==0:return ((),) if d==0 else ()
    return tuple((i,)+v for i in range(3) if i<=d for v in bounded(n-1,d-i))

def prod_coeff(forms,target,p):
    n=len(target);f={(0,)*n:1}
    for L in forms:
        g={}
        for e,c in f.items():
            for i,a in enumerate(L):
                if a and e[i]<target[i]:
                    t=e[:i]+(e[i]+1,)+e[i+1:];g[t]=(g.get(t,0)+a*c)%p
        f={e:c for e,c in g.items() if c}
    return f.get(tuple(target),0)

def residue_checks():
    rng=Random(20261217);count=0; nonzero=0
    for p in (5,7,11):
        for n in range(2,6):
            for _ in range(2):
                while True:
                    A=[[rng.randrange(p) for _ in range(n)] for __ in range(n)]
                    if rank(A,p)==n:break
                cols=list(zip(*A));d=n-1
                pairs=[(I,J) for k in range(n) for I in combinations(range(d),k) for J in combinations(range(n),d-k)]
                rng.shuffle(pairs)
                @lru_cache(None)
                def per(counts):
                    return prod_coeff([cols[j] for j in range(n) for _ in range(counts[j])],[1]*n,p)
                tested=0
                for I,J in pairs:
                    grad=[tuple(int(i==j) for i in range(d)) for j in I]+[cols[j][:d] for j in J]
                    if rank(grad,p)!=d:continue
                    ids=[j for j in range(n) for _ in range(1 if j in J else 2)]
                    forms=[cols[j] for j in ids]
                    target=[1+int(i in I) for i in range(d)]+[2]
                    c=prod_coeff(forms,target,p)
                    dirs=list(I)+[n-1]
                    states={0:1}
                    for i in dirs:
                        nxt={}
                        for mask,a in states.items():
                            for j,L in enumerate(forms):
                                if not (mask>>j)&1 and L[i]:
                                    v=mask|(1<<j);nxt[v]=(nxt.get(v,0)+a*L[i])%p
                        states={m:a for m,a in nxt.items() if a}
                    rhs=0;any_per=False
                    for mask,a in states.items():
                        counts=[0]*n
                        for j,k in enumerate(ids):
                            if not(mask>>j)&1:counts[k]+=1
                        val=per(tuple(counts))
                        any_per|=bool(val);rhs=(rhs+a*val)%p
                    assert rhs==pow(2,len(dirs),p)*c%p
                    if c:assert any_per;nonzero+=1
                    count+=1;tested+=1
                    if tested>=15:break
    print('residue derivative identities',count,'nonzero residues',nonzero,'PASS',flush=True)


def local_checks():
    count=0
    for p in (5,7,11):
        for t in range(1,7):
            E=[bounded(t,d) for d in range(2*t+1)]; idx=[{e:i for i,e in enumerate(ed)} for ed in E]
            z=[0]*(t-1)+[1]
            W=[[int(j==i)-int(j==t-1) for j in range(t)] for i in range(t-1)]
            def mul(v,d,L):
                if d>=2*t:return ()
                out=[0]*len(E[d+1]);
                for c,e in zip(v,E[d]):
                    if c:
                        for j,a in enumerate(L):
                            if a and e[j]<2:
                                f=e[:j]+(e[j]+1,)+e[j+1:];k=idx[d+1][f];out[k]=(out[k]+a*c)%p
                return tuple(out)
            T=[((1,),)]
            for d in range(1,2*t+1):T.append(rref([mul(v,d-1,L) for v in T[-1] for L in W],p))
            K=[() for _ in range(2*t+1)]
            if 2*t>=3:
                # pair cubes in local difference space
                K[3]=rref([mul(mul(mul((1,),0,L),1,L),2,L) for a,b in combinations(range(t),2) for L in [[int(i==a)-int(i==b) for i in range(t)]]],p)
                for d in range(4,2*t+1): K[d]=rref([mul(v,d-1,L) for v in K[d-1] for L in W],p)
            for d in range(2*t+1):
                td=T[d];kd=K[d];Tnext=T[d+1] if d<2*t else ()
                expected=len(E[d])-(comb(t,d-1) if 0<=d-1<=t else 0)
                assert len(td)==expected,(p,t,d,len(td),expected)
                nextz=[mul(v,d,z) for v in td]
                null=len(td)+len(Tnext)-rank(list(Tnext)+nextz,p)
                assert len(kd)==null,(p,t,d,len(kd),null)
                assert all(in_span(td,v,p) and in_span(Tnext,mul(v,d,z),p) for v in kd)
                # Squarefree restriction of T, and conductor stability under z^2.
                sq=[j for j,e in enumerate(E[d]) if max(e,default=0)<=1]
                assert len(td)-rank([[v[j] for j in sq] for v in td],p)==len(kd)
                if d+2<=2*t:
                    assert all(in_span(T[d+2],mul(mul(v,d,z),d+1,z),p) for v in kd)
                count+=1
    print('local Hilbert and conductor identities',count,'PASS',flush=True)


def is_connected(normals,p,r):
    # Components via fundamental circuits relative to a selected basis.
    if r<=1:return True
    B=[]
    for v in normals:
        if rank(B+[v],p)>len(B):B.append(v)
    assert len(B)==r
    parent=list(range(r))
    def root(i):
        while parent[i]!=i:i=parent[i]
        return i
    for v in normals:
        support=[i for i in range(r) if rank(B[:i]+B[i+1:]+[v],p)==r]
        for j in support[1:]:parent[root(j)]=root(support[0])
    return len({root(i) for i in range(r)})==1


def flat_checks():
    rng=Random(35); count=0;bad=0; exceptional=0
    for p in (5,7,11):
        for n in range(3,7):
            for _ in range(6):
                while True:
                    A=[[rng.randrange(p) for _ in range(n)] for __ in range(n)]
                    if rank(A,p)==n:break
                V=inverse(A,p)
                normals=[tuple(int(i==j) for j in range(n)) for i in range(n)]+list(zip(*A))
                flats={()}
                for a in normals:
                    flats|={rref(list(F)+[a],p) for F in tuple(flats) if len(F)<n-1}
                for F in flats:
                    r=len(F)
                    if not 1<=r<n:continue
                    I=[i for i in range(2*n) if in_span(F,normals[i],p)]
                    s=sum(i<n for i in I);c=len(I)-s
                    if not is_connected([normals[i] for i in I],p,r):continue
                    m=2*(c-s);b=r-s
                    assert c<=r and s<=r and m<=2*b
                    if r>=2:assert c>=1 and s>=1
                    assert m<=max(2,2*n-4)
                    if m>b and any(k%p==0 for k in range(b,m)):
                        bad+=1
                        assert c-s>=(p+1)//2 and p<=2*n-5
                    # Test the endpoint classification at the integer 2n-5 independently of
                    # the characteristic (when prime >=5).
                    if n>=5 and m>b and 2*n-5 in range(b,m):
                        assert (r,c,s)==(n-1,n-1,1)
                        j=next(j for j in range(n) if n+j not in I)
                        i=next(i for i in range(n) if i in I)
                        assert V[j][i]==0 and sum(x==0 for x in V[j])==1
                        assert sum(V[k][i]==0 for k in range(n))==1
                        exceptional+=1
                    count+=1
    print('connected flat rank bounds',count,'resonant',bad,'endpoint',exceptional,'PASS',flush=True)

if __name__=='__main__':
    local_checks();flat_checks();residue_checks()
