from math import gcd,prod
from fractions import Fraction as F
from collections import Counter
import sympy as sp

def ordinary(beta,n):
    x=beta**n+1; gamma=7-beta
    while x%gamma==0:x//=gamma
    return x

def odddiv(d,n):return n%d==0 and (n//d)%2==1
C=Counter()
# Number-theoretic equivalence, without cap on direct valuations or squarefreeness.
for beta in (2,5):
    for d in range(1,301):
        o=ordinary(beta,d)
        for a in range(1,301):
            assert ( (beta**a+1)%o==0 ) == (odddiv(d,a) or (beta==2 and d==2))
            C['ordinary_divisibility']+=1
# Squarefree ordinary source controls, not actual forest pairs.
for beta,max_n in [(2,70),(5,32)]:
    src={}
    for n in range(1,max_n+1):
        f=sp.factorint(ordinary(beta,n))
        if all(k==1 for k in f.values()): src[n]=set(map(int,f))
    for n,P in src.items():
        for m,Q in src.items():
            if n==m:continue
            missing=[d for d in range(1,m+1) if odddiv(d,m) and not odddiv(d,n) and not(beta==2 and d==2)]
            ms=[d for d in missing if not any(d!=x and d%x==0 for x in missing)]
            seen=set()
            for d in ms:
                cand={p for p in Q-P if (pow(beta,d,p)+1)%p==0}
                assert cand and not (cand&seen)
                seen|=cand
                C['minimal_witnesses']+=1
            gain=prod(F(p+1,p) for p in Q-P)-1
            assert gain>=sum((F(1,ordinary(beta,d)) for d in ms),F(0))
            C['source_pairs']+=1
print(dict(sorted(C.items())))
