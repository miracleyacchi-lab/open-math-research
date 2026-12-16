from collections import Counter
from random import Random
from fractions import Fraction
from math import prod
rng=Random(1052)
counts=Counter()
def vp(n,q):
    assert n!=0
    z=0
    while n%q==0:n//=q;z+=1
    return z
def check(b, h, w, parents, D0, C, reference=None, E=None):
    q=7-b; N=len(h)
    alpha=h if b==2 else w
    beta=w if b==2 else h
    child=[[] for _ in h]; roots=[]
    for i,p in enumerate(parents):
        (roots if p<0 else child[p]).append(i)
    def path(i):
        while i>=0:
            yield i;i=parents[i]
    visible=[i for i in range(N) if not any(v in C for v in path(i))]
    assert all(not any(j in C for j in list(path(i))[1:]) for i in C)
    a0=sum(alpha[i] for i in visible);b0=sum(beta[i] for i in visible)
    d=min(sum(alpha[j] for j in path(i)) for i in C)
    t=min(sum(beta[j] for j in path(i)) for i in C)
    def eval(i,cut):
        if i in cut:return -1
        return (2**h[i]*5**w[i])*prod(eval(j,cut) for j in child[i])-1
    Q=D0*prod(eval(i,set()) for i in roots)
    Qc=D0*prod(eval(i,C) for i in roots)
    assert (Q-Qc)%b**d==0
    assert (Q-Qc)%q**(t+vp(D0,q))==0
    assert (Qc>0)==(len(C)%2==0)
    M=D0*b**a0*q**b0
    assert abs(Qc)<2**len(C)*M
    exception=(D0==1 and len(C)%2==0 and all(2**h[i]*5**w[i]==2 and child[i] and sum(j in C for j in child[i])%2==0 for i in visible))
    assert (Qc==1)==exception
    if Q>1 and Qc!=1:assert b**min(d,vp(Q-1,b))<=abs(Qc-1)<2**len(C)*M+1
    if E is not None:
        assert Q==b**E+1
        if len(C)==1:
            v=next(iter(C)); anc=set(path(v))-{v}
            Ainc=sum(alpha[i] for i in visible if i not in anc)
            assert b**alpha[v] < b**Ainc*q**b0*(2*D0+1)
            counts['actual_singleton']+=1
        if reference is not None and E!=reference and len(C)%2:
            Qref=b**reference+1
            ell=vp(Q-Qref,q)
            assert q**min(t+vp(D0,q),ell)<=abs(Qc-Qref)<2**len(C)*M+Qref
            counts['actual_reference']+=1
    counts['cuts']+=1
for _ in range(8000):
    n=rng.randrange(1,30)
    parents=[rng.randrange(-1,i) for i in range(n)] # parent index smaller
    h=[rng.randrange(1,7) for _ in range(n)]
    w=[rng.randrange(0,5) for _ in range(n)]
    if _%6==0:h=[1]*n;w=[0]*n
    for j in range(n):
        if j not in parents and h[j]==1 and w[j]==0:h[j]=2
    C=set()
    for i in range(n):
        if rng.random()<.2:
            j=parents[i]
            while j>=0 and j not in C:j=parents[j]
            if j<0:C.add(i)
    if not C:C={rng.randrange(n)}
    check(2,h,w,parents,5**rng.randrange(0,4) if _%6 else 1,C)
    check(5,h,w,parents,2**rng.randrange(0,4) if _%6 else 1,C)
# Explicit exception and nonexception variants.
for b in [2,5]:
    for k in range(1,8):
        check(b,[1]+[2]*k,[0]*(k+1),[-1]+[0]*k,1,set(range(1,k+1)))
# Actual known single-five balances, including e=1 controls outside H2.
for a,e,P in [(2,1,[3]),(6,1,[3,7,13]),(18,4,[3,7,11,13,19,37,79,109,157,313])]:
    for b,E in [(2,a),(5,e)]:
        q=7-b;Q=b**E+1
        D0=q**vp(Q,q)
        forest=[];parents=[]
        def visit(p,parent):
            j=len(forest);forest.append(p);parents.append(parent)
            for r in P:
                if (p+1)%r==0:visit(r,j)
        for p in P:
            if Q%p==0:visit(p,-1)
        assert len(set(forest))==len(forest)
        if not forest:continue
        h=[vp(p+1,2) for p in forest];w=[vp(p+1,5) for p in forest]
        for mask in range(1,1<<len(forest)):
            C={i for i in range(len(forest)) if mask>>i&1}
            def ok(i):
                j=parents[i]
                while j>=0:
                    if j in C:return False
                    j=parents[j]
                return True
            if all(ok(i) for i in C):
                for r in [1,E+4,E+20]:check(b,h,w,parents,D0,C,r,E)
def divisors(n):return [d for d in range(1,n+1) if n%d==0]
def mu(n):
    ans=1
    for p in range(2,n+1):
        if n%p==0:
            n//=p;ans=-ans
            if n%p==0:return 0
    return ans
for b in [2,5]:
    for g in range(1,9):
        for h in range(1,70,2):
            rad=prod(p for p in divisors(h) if p>1 and len(divisors(p))==2)
            C=prod(Fraction(b**(g*d)+1)**mu(h//d) for d in divisors(h))
            assert C.denominator==1 and vp(C.numerator-1,b)==g*h//rad
            counts['cell_valuations']+=1
print(dict(sorted(counts.items())))
print('PASS: exact arithmetic controls only; no new UPN examples and no universal proof by sampling.')
