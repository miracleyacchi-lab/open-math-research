from fractions import Fraction
from math import prod
import random

rng = random.Random(105220261215)
def L(x): return x if x>=1 else 1-x
def vp(x,b):
    if not x: return float('inf')
    k=0
    while x%b==0:
        k+=1; x//=b
    return k

# Independent exact exhaustive envelope check for small signed integers.
envelope=0
from itertools import product
for m in (2,4,10,50):
    for k in range(5):
        for xs in product(range(-3,4),repeat=k):
            assert L(m*prod(xs)-1)<=m*prod(map(L,xs))
            envelope+=1
for A in (2,3,26,626):
    for k in range(1,5):
        for zs in product(range(-3,4),repeat=k):
            assert 0<abs(A*prod(zs)-1)<=A*prod(map(L,zs))

class Forest:
    def __init__(self,parents,ms):
        self.parents=parents; self.ms=ms
        self.roots=[i for i,p in enumerate(parents) if p<0]
        self.children=[[j for j,p in enumerate(parents) if p==i] for i in range(len(ms))]
        self.anc=[]; self.sub=[]
        for i,p in enumerate(parents):
            self.anc.append(self.anc[p]+[p] if p>=0 else [])
        for i in range(len(ms)):
            self.sub.append({j for j in range(len(ms)) if j==i or i in self.anc[j]})
        self.labels=self.eval_nodes({})
        self.Q=prod(self.labels[i] for i in self.roots)
        self.D=prod(ms)
        self.Dv=[prod(ms[j] for j in self.sub[i]) for i in range(len(ms))]
    def eval_nodes(self,marks):
        z=[None]*len(self.ms)
        for i in range(len(z)-1,-1,-1):
            z[i]=marks[i] if i in marks else self.ms[i]*prod(z[j] for j in self.children[i])-1
        return z
    def check(self,marks,A,b):
        S=set(marks)
        assert S and all(not (S&set(self.anc[i])) for i in S)
        B=A*self.Q
        z=self.eval_nodes(marks); Z=prod(z[i] for i in self.roots)
        D_out=self.D//prod(self.Dv[i] for i in S)
        cap=A*D_out*prod(L(t) for t in marks.values())
        dep=min(vp(self.labels[i]-t,b)+sum(vp(self.ms[j],b) for j in self.anc[i]) for i,t in marks.items())
        assert vp(self.Q-Z,b)>=dep
        d=min(vp(B-1,b),dep)
        assert b**d<=abs(A*Z-1)<=A*prod(L(z[i]) for i in self.roots)<=cap
        return d,dep,cap
    def frontiers(self,b,A,source=False):
        c=[vp(m,b) for m in self.ms]
        depth=[c[i]+sum(c[j] for j in self.anc[i]) for i in range(len(c))]
        sign=[1 if vp(p-1,b)>=vp(p+1,b) else -1 for p in self.labels]
        a=[sum(c[j] for j in self.anc[i])+vp(p-sign[i],b) for i,p in enumerate(self.labels)]
        if any(x==float('inf') for x in a):
            return 0
        record=[max(a[j] for j in self.anc[i]+[i]) for i in range(len(c))]
        assert all(r>=d for r,d in zip(record,depth))
        count=0
        if not source:
            # Verify counting and inclusion even on source-blind instances.
            pass
        for signed,ds,sg in [(False,depth,[-1]*len(c)),(True,record,sign)]:
            M=max(ds); rsum=0; counted=[0]*len(c)
            for t in range(1,M+1):
                S={i:sg[i] for i,p in enumerate(self.parents) if (0 if p<0 else ds[p])<t<=ds[i]}
                assert S
                U=set().union(*(self.sub[i] for i in S))
                assert U=={i for i,d in enumerate(ds) if d>=t}
                assert sum(len(self.sub[i]) for i in S)==len(U)
                minus=sum(v==-1 for v in S.values()); rsum+=minus
                for i in U: counted[i]+=1
                d,dep,cap=self.check(S,A,b)
                assert dep>=t
                if source:
                    assert d==dep
                    assert b**t*prod(self.ms[i] for i in U)<=A*self.D*2**minus
                if signed and t<=max(depth):
                    S0={i for i,p in enumerate(self.parents) if (0 if p<0 else depth[p])<t<=depth[i]}
                    assert {i for i,v in S.items() if v==-1}<=S0
                count+=1
            assert counted==ds
            if signed:
                assert rsum==sum(ds[i]-(0 if p<0 else ds[p]) for i,p in enumerate(self.parents) if sg[i]==-1)
                assert rsum<=sum(c)
            else: assert rsum==sum(c)
            if source:
                # Exact multiplicative form of integrated logarithmic moment.
                assert b**(M*(M+1)//2)*prod(m**ds[i] for i,m in enumerate(self.ms))<=(A*self.D)**M*2**rsum
        return count

synthetic=threshold=0
for _ in range(1000):
    n=rng.randint(1,14)
    parents=[-1]+[rng.randrange(-1,i) for i in range(1,n)]
    ms=[2**rng.randint(1,5)*5**rng.randint(0,4) for i in range(n)]
    f=Forest(parents,ms)
    if min(f.labels)<7 or any(p%5==0 for p in f.labels): continue
    F=prod(Fraction(p+1,p) for p in f.labels)
    assert f.Q*F==f.D
    for _ in range(5):
        S=[]
        for i in rng.sample(range(n),n):
            if rng.randrange(2) and all(i not in f.sub[j] and j not in f.sub[i] for j in S):
                S.append(i)
        if not S:S=[0]
        marks={i:rng.randint(-10,10) for i in S}
        A=rng.choice([2,3,26,626])
        for b in [2,5]:
            f.check(marks,A,b); synthetic+=1
    for b in [2,5]: threshold+=f.frontiers(b,rng.choice([2,3,26,626]))

# Small genuine exact source quotient groups, not necessarily the assigned H2.
# Construct every ordinary descendant of each root, rejecting duplicates/forbidden
# primes and nonintegrality. All factors here small, trial division exact.
def factor(x):
    out=[]; k=2
    while k*k<=x:
        while x%k==0:out.append(k);x//=k
        k+=1 if k==2 else 2
    if x>1:out.append(x)
    return out
actual=actual_threshold=actual_subsets=0
for b in (2,5):
    for n in range(1,6):
        for q in (3,5,7):
            N=n*q
            if b**N>10**10:continue
            A=b**n+1; B=b**N+1
            assert B%A==0
            Q=B//A
            parents=[]; ms=[]; labels=[]; seen=set()
            def add(p,par):
                if p in seen or p<7 or p in (2,5):raise ValueError
                seen.add(p); i=len(ms); labels.append(p);parents.append(par)
                fs=factor(p+1);ms.append(prod(k for k in fs if k in (2,5)))
                for child in fs:
                    if child not in (2,5):add(child,i)
            try:
                for p in factor(Q):add(p,-1)
            except ValueError:continue
            if not labels:continue
            f=Forest(parents,ms); assert f.Q==Q and f.labels==labels
            F=Fraction(f.D,Q)
            if F>=2:continue
            actual+=1
            actual_threshold+=f.frontiers(b,A,source=True)
            for i in range(len(ms)):
                for t in (-1,1):
                    d,dep,cap=f.check({i:t},A,b)
                    assert d==dep<N
                    assert b**dep*f.Dv[i]<=A*f.D*L(t)
                    actual_subsets+=1
print('PASS',envelope,'exhaustive integer row envelope controls')
print('PASS',synthetic,'synthetic signed substitution/valuation/factor controls')
print('PASS',threshold,'synthetic depth/record threshold incidence controls')
print('PASS',actual,'small exact quotient forests;',actual_threshold,'depth/record thresholds;',actual_subsets,'signed singletons')
print('LIMIT exact arithmetic controls, not a proof of actual H2 existence, absolute X cap or Lean')
