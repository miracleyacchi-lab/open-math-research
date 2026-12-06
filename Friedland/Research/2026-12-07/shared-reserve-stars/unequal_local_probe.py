"""Find a local unequal-star witness; no assertion that other sources recover."""
from random import Random
from itertools import product,combinations
from star_search import data
from verify import rank
from residual import build
import numpy as np

def probe():
    rng=Random(1977)
    for trial in range(12000):
        a=rng.randrange(7,13);b=rng.randrange(a,a+5);c=rng.randrange(b,min(80,(a-1)*(b-1))+1)
        r=(a*b*c+a+b+c-3)//(a+b+c-2);m=[r//b+int(i<r%b) for i in range(b)];q=[a-i for i in m];s=[c-i for i in m]
        if not r%b or min(q)<2:continue
        g=rng.randrange(b)
        # Include a deliberately overcomplete source, minimal support elsewhere.
        T=[[] for _ in m];p=[0]*b
        order=list(range(b));rng.shuffle(order)
        for h in order:
            L=0;choice=[j for j in range(b) if j!=h]
            while L<m[h]-1+(2 if h==g else 0) and choice:
                j=max(choice,key=lambda j:(q[j]*s[j]-r+m[j]-(q[j]-1)*p[j])/(q[j]-1)+rng.uniform(-m[h],m[h]))
                choice.remove(j)
                if p[j]+m[h]>s[j]:continue
                T[h].append(j);p[j]+=m[h];L+=q[j]-1
        q,s,p,x,H=data(a,c,m,T)
        if x[g]<3 or len(T[g])<2 or any(p[j]>s[j] for j in range(b)):continue
        cand=[j for j in T[g] if H[j]>=m[g]]
        if len(cand)<2:continue
        # Test old common-reserve star on this source only.
        def pool(R):return sum(m[h] for h in range(b) if h!=g and h not in T[g] and all(j not in T[h] for j in R))
        old=False
        for k in range(1,len(cand)+1):
            for R in combinations(cand,k):
                ell=min(H[j]//m[g] for j in R);ell=min(ell,pool(R)//m[g])
                if sum(min(ell,q[j]-1) for j in R)>=x[g]:old=True;break
            if old:break
        if old:continue
        for ds in product(*(range(1+min(q[j]-1,H[j]//m[g],x[g])) for j in cand)):
            if sum(ds)!=x[g]:continue
            R=tuple(j for j,d in zip(cand,ds) if d);N={j:m[g]*d for j,d in zip(cand,ds) if d};total=sum(N.values())
            if pool(R)<total or len(set(N.values()))<2:continue
            if any(H[k]<total-sum(min(N[j],(q[k]-1)*m[j]) for j in R if j!=k and k not in T[j]) for k in R):continue
            print('LOCAL',repr((a,b,c,r,m,T,g,R,N,x,H,pool(R))),flush=True)
            for prime in (1009,1013):
                B,h,w,C=build(a,b,c,m,T,prime)
                rr=rank(np.vstack([B[j,g] for j in R]),prime)
                assert rr==m[g]*x[g]
                print('GF',prime,'stack rank',rr,'height',sum(h[j] for j in R),'other_complement_defect',C,flush=True)
            return
    print('NO_LOCAL_FOUND',flush=True)
if __name__=='__main__':probe()
