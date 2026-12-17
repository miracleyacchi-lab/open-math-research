#!/usr/bin/env python3
"""Exact finite-field regressions for the mixed four-form theorem.

These checks are supplementary; the arbitrary-field proof is algebraic.
No third-party packages are needed.
"""
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter

def rank(A,p):
    A=[list(v) for v in A]
    if not A: return 0
    k=0
    for j in range(len(A[0])):
        i=next((i for i in range(k,len(A)) if A[i][j]%p),None)
        if i is None: continue
        A[k],A[i]=A[i],A[k]
        u=pow(A[k][j]%p,-1,p)
        A[k]=[a*u%p for a in A[k]]
        for i in range(k+1,len(A)):
            u=A[i][j]%p
            A[i]=[(a-u*b)%p for a,b in zip(A[i],A[k])]
        k+=1
        if k==len(A): break
    return k

def det3(A,p):
    return sum(((-1)**sum(s[i]>s[j] for i in range(3) for j in range(i+1,3)))*
               A[0][s[0]]*A[1][s[1]]*A[2][s[2]]
               for s in permutations(range(3)))%p

def mul(f,m,p):
    g={}
    for e,a in f.items():
        for j,b in enumerate(m):
            if e[j]==2 or not b: continue
            d=list(e); d[j]+=1; d=tuple(d)
            g[d]=(g.get(d,0)+a*b)%p
    return {e:a for e,a in g.items() if a}

def check(p):
    V=[v for v in product(range(p),repeat=3)
       if any(v) and next(a for a in v if a)==1]
    C=[e for e in product(range(3),repeat=3) if sum(e)==3]
    triples={}
    for t in combinations_with_replacement(range(len(V)),3):
        g={(0,0,0):1}
        for i in t: g=mul(g,V[i],p)
        triples[t]=g
    stats=Counter(); total=0
    for s in combinations_with_replacement(range(len(V)),4):
        total+=1
        if mul(triples[s[:3]],V[s[3]],p): continue
        A=[V[i] for i in s]
        lam=[(-1)**j*det3(A[:j]+A[j+1:],p)%p for j in range(4)]
        if not any(lam): continue
        B=[[triples[s[:j]+s[j+1:]].get(e,0) for j in range(4)] for e in C]
        assert rank(B+[lam],p)==rank(B,p),(p,s)
        stats[sum(bool(a) for a in lam)]+=1
    print("F",p,"projective restrictions",len(V),"multisets",total,
          "vanishing rank-three quartics by circuit size",dict(stats),"PASS")

def check_patterns():
    S=[(i,) for i in range(3)]+list(combinations(range(3),2))
    canonical=set(); count=0
    for pat in combinations_with_replacement(S,4):
        if any(len(set().union(*t))<3 for t in combinations(pat,3)): continue
        if any(pat.count((i,))>1 for i in range(3)): continue
        count+=1
        canonical.add(min(tuple(sorted(tuple(sorted(pi[i] for i in s)) for s in pat))
                          for pi in permutations(range(3))))
        exponents=Counter(tuple(t.count(i) for i in range(3)) for t in product(*pat))
        assert any(max(e)<=2 and c==1 for e,c in exponents.items()),pat
    assert (count,len(canonical))==(18,5)
    print("no-dense support patterns",count,"labeled",len(canonical),"up to permutation PASS")

if __name__=="__main__":
    check_patterns()
    check(5)
    check(7)
