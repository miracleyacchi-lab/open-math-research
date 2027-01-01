from sympy import factorint
from math import prod
from fractions import Fraction
for n in (6,60,90,87360,146361946186458562560000):
    E=dict(sorted(factorint(n).items()))
    R=[p for p in E if p==2 or E[p]>1]
    D={p:factorint(p**e+1) for p,e in E.items()}
    assert all(set(d)<=set(E) for d in D.values())
    def root(q):
        while q not in R:
            p,=[p for p in E for _ in range(D[p].get(q,0))]
            assert p in R or p>q
            q=p
        return q
    B={i:[p for p in E if root(p)==i] for i in R}
    A={(i,j):sum(D[p].get(j,0) for p in B[i]) for i in R for j in R}
    F={i:prod(Fraction(Ep+1,Ep) for Ep in (p**E[p] for p in B[i])) for i in R}
    for i in R:
        assert i**E[i]*F[i]==prod(j**A[i,j] for j in R)
        assert sum(A[j,i] for j in R)==E[i]+(i==2)
    for k in range(1,1<<(len(R)-1)):
        S={p for t,p in enumerate(R[1:]) if k>>t&1}
        T=set(R)-S
        I=prod(j**A[i,j] for i in T for j in S)
        O=prod(j**A[i,j] for i in S for j in T)
        h=sum(A[i,2] for i in S)
        assert I<O<2*I and O==I*prod(F[i] for i in S)
        assert I>2**(h-1) and h>=sum(len(B[i]) for i in S)
    print(n, B, [[A[i,j] for j in R] for i in R], 'OK')
