from math import gcd,prod
from itertools import product
from fractions import Fraction
from random import Random
from collections import Counter
from sympy import isprime

def audit():
    cnt=Counter();rng=Random(1052)
    for _ in range(60000):
        beta=rng.choice((2,3,5,7)); choices=[v for v in range(2,80) if gcd(beta,v)==1]
        b1,b2=rng.sample(choices,2); c=rng.choice(choices+[1]); Q=c*b1*b2; k=0
        while beta**(k+1)<=Q:k+=1
        d=Q-beta**k
        if not 0<d<beta**k:continue
        s1,s2=rng.randrange(0,12),rng.randrange(0,12);u1,u2=beta**s1,beta**s2
        r1,r2=rng.randrange(1,60),rng.randrange(1,60);R=r1*r2;A=b1*b2
        p1,p2=u1*b1-r1,u2*b2-r2
        if min(p1,p2)<=0:continue
        f=c*p1*p2-beta**k*u1*u2
        if f<=0:continue
        assert u1*b1*d>r1*Q and u2*b2*d>r2*Q
        assert (A*f-R*d)%min(beta**k,u1,u2)==0
        assert (f-c*R)%min(u1,u2)==0
        cnt['positive_affine']+=1
        if R%A==0 or f==c*R:continue
        assert Q<d*A*(A*f+R*d)
        assert Q<max(2*d**3*f**3,2*R**4*d**7*f)
        cnt['affine_bound']+=1
        for us,ut,rs,rt,bs,P in [(u1,u2,r1,r2,b1,b2),(u2,u1,r2,r1,b2,b1)]:
            ds=us*d-c*P*rs
            assert ds>0 and P*f+rt*ds==ut*P*ds-rt*beta**k*us
            if us==min(u1,u2):
                assert us<=abs(c*R-f)
                if c*R>f:
                    assert Q<2*R*d or A*rs<R**2*d**3
                    cnt['large_CR_cut']+=1
                else:cnt['small_CR_cut']+=1
    known=[{2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},{2:6,3:1,5:1,7:1,13:1},{2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}]
    for fs in known:
        assert prod(p**e+1 for p,e in fs.items())==2*prod(p**e for p,e in fs.items())
        ordinary={p for p,e in fs.items() if p!=2 and e==1};special=set(fs)-ordinary
        parent={p: next(q for q,e in fs.items() if (q**e+1)%p==0) for p in ordinary}
        assert all(sum((q**e+1)%p==0 for q,e in fs.items())==1 for p in ordinary)
        def ancestors(p):
            seq=[]
            while p in ordinary:
                p=parent[p];seq.append(p)
            return seq
        for beta in special:
            D=sorted(p for p in ordinary if ancestors(p)[-1]==beta);N=fs[beta];anc={p:set(ancestors(p)) for p in D}
            for mask in range(1<<len(D)):
                T={p for i,p in enumerate(D) if mask>>i&1};V=set(D)-T
                if any(anc[p]&T for p in V):continue
                k=N-sum(next(h for h in range(1,80) if (p+1)%beta**h!=0)-1 for p in V)
                if k<0:continue
                f=Fraction(beta**N+1,beta**N)*prod(Fraction(p+1,p) for p in V)
                Q=beta**k*f
                assert Q.denominator==1
                d=int(Q)-beta**k
                if not 0<d<beta**k:continue
                cnt['actual_prefixes']+=1
                V=sorted(V)
                for msk in range(1,1<<len(V)):
                    S=[p for i,p in enumerate(V) if msk>>i&1]
                    if any(p in anc[q] or q in anc[p] for i,p in enumerate(S) for q in S[i+1:]):continue
                    m=len(S);assert prod(S)<=beta**N+1
                    assert d**m*(beta**N+1)>m**m*beta**(k*m)
                    cnt['actual_antichains']+=1
    for t in [397000,450000]:
        b=25001;u=129000
        assert (2*t+3*b+(u if t==397000 else 0))<1000000
    return dict(sorted(cnt.items()))
if __name__=='__main__':print(audit())
