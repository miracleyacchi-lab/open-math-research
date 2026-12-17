# Characteristic-five pair multiplication experiment
2026-12-17 JST. Not a general-field rank theorem. For L=sum x_i, M=sum a_i x_i in F5[x_1,...,x_6]/(x_i^3), normalize two distinct ratios to 0,1. The linear map N -> L^4 M^4 N is computed exactly. The coefficient of bounded exponent e of degree 8 in L^4 M^4 equals (4!)^2/(prod e_i!) times [t^4] prod (1+a_i t)^{e_i}; (4!)^2=1 mod 5. All 625 ordered tuples normalized at the first two coordinates checked. For arbitrary nonproportional L,M with L dense over F5, permute and use M -> (M-cL)/d; by L^5=0 this only scales L^4 M^4 by d^-4. Not a computation over algebraic closure.
```text
(2, 1, 1, 1, 1) {4: 84}
(2, 2, 1, 1) {4: 234}
(2, 2, 2) {4: 36}
(3, 1, 1, 1) {4: 96}
(3, 2, 1) {4: 132}
(3, 3) {4: 6}
(4, 1, 1) {3: 27}
(4, 2) {3: 8}
(5, 1) {0: 2}
```
```python
from itertools import product
from collections import Counter,defaultdict
from math import factorial, comb
def rank_mod(M,p):
    M=[list(r) for r in M]; piv=0
    for j in range(len(M[0])):
        k=next((k for k in range(piv,len(M)) if M[k][j]%p),None)
        if k is None:continue
        M[piv],M[k]=M[k],M[piv]; inv=pow(M[piv][j]%p,-1,p)
        M[piv]=[a*inv%p for a in M[piv]]
        for k in range(piv+1,len(M)):
            a=M[k][j]%p
            M[k]=[(x-a*y)%p for x,y in zip(M[k],M[piv])]
        piv+=1
        if piv==len(M):break
    return piv
E=[e for e in product(range(3), repeat=6) if sum(e)==8]
F=[e for e in product(range(3), repeat=6) if sum(e)==9]
def coeff(a,e):
    c=[1,0,0,0,0]
    for i,ei in enumerate(e):
        for k in range(ei):
            c=[(c[j]+(a[i]*c[j-1] if j else 0))%5 for j in range(5)]
    den=1
    for k in e:den*=factorial(k)
    return c[4]*pow(den,-1,5)%5
D=defaultdict(Counter)
for bc in product(range(5),repeat=4):
    a=(0,1)+bc
    P={e:coeff(a,e) for e in E}
    M=[[P[e[:j]+(e[j]-1,)+e[j+1:]] if e[j] else 0 for j in range(6)] for e in F]
    pat=tuple(sorted(Counter(a).values(),reverse=True))
    D[pat][rank_mod(M,5)]+=1
for pat,cts in sorted(D.items()):print(pat,dict(cts))
```
