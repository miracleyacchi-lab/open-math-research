from itertools import combinations
from math import prod
from fractions import Fraction

def factors(n):
    out={}
    d=2
    while d*d<=n:
        while n%d==0:
            out[d]=out.get(d,0)+1;n//=d
        d+=1
    if n>1:out[n]=out.get(n,0)+1
    return out

ps=[2,3,5,7,11]
crt=0; split=0; budgets=0; shell=0
for mask in range(16):
    extra={p for j,p in enumerate(ps[1:]) if mask>>j&1}
    for r in range(1,len(ps)+1):
        for sub in combinations(ps,r):
            d=prod(sub);rho=prod(2 if p in extra else 1 for p in sub)
            allowed=[x for x in range(d) if all(x%p==0 or (p in extra and x%p==p-1) for p in sub)]
            assert len(allowed)==rho
            for X in [1,17,113]:
                a=sum(all(x%p==0 or (p in extra and x%p==p-1) for p in sub) for x in range(X+1,2*X+1))
                assert abs(a-Fraction(X*rho,d))<=rho
                crt+=1
    v=prod(Fraction(p-(2 if p in extra else 1),p) for p in ps)
    base=prod(Fraction(p-1,p) for p in ps)
    assert v==base*prod(Fraction(p-2,p-1) for p in extra)
    split+=1
for n in [6,60,90,87360,146361946186458562560000]:
    F=factors(n); assert prod(p**f+1 for p,f in F.items())==2*n
    P={p for p,f in F.items() if p>2 and f==1}; R={p for p,f in F.items() if p>2 and f>=2}
    for S in [P,{p for p in P if not (set(factors(p+1))&P)}]:
        m={q:sum((p+1)%q==0 for p in S) for q in set().union(*(set(factors(p+1)) for p in S)) if q>2}
        for q,k in m.items():
            assert q in F and k<=F[q]; budgets+=1
        for y in [3,5,7,11,31,127]:
            for g in [1,2,4]:
                rich={q for q in R if q<=y and m.get(q,0)>g}
                drop={p for p in S if any(q<=y and q not in rich for q in factors(p+1) if q>2)}
                assert len(drop)<=y*g
                assert all(not any(q<=y and q not in rich for q in factors(p+1) if q>2) for p in S-drop)
                shell+=1
print(dict(crt=crt,euler=split,valuation=budgets,discard=shell))
