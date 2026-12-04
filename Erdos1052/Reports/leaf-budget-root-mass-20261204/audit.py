from math import prod
from random import Random
from sympy import factorint, primepi
import json

def v(n,p):
    k=0
    while n%p==0: n//=p; k+=1
    return k

def closure(x):
    seen=set(); children={}
    def add(y):
        for p,m in factorint(y).items():
            p=int(p)
            if p in (2,5): continue
            if m!=1 or p in seen: return False
            seen.add(p)
            children[p]=[int(q) for q in factorint(p+1) if q not in (2,5)]
            if not add(p+1): return False
        return True
    if not add(x): return None
    return [int(p) for p in factorint(x) if p not in (2,5)],children

def tree(p,ch):
    return [p]+[q for c in ch[p] for q in tree(c,ch)]

def affine(p,mark,ch,b):
    if p==mark: return (p+1)//b**v(p+1,b),1
    cs=[q for q in ch[p] if mark in tree(q,ch)]
    assert len(cs)==1
    q=cs[0]; C,D=affine(q,mark,ch,b); A=(p+1)//q
    return A*C,A*D+1

def check_pairs(pairs,V,W):
    m=len(pairs)
    assert 2*m**3<=9*V*W
    for i,t in enumerate(sorted(W*h+V*w for h,w in pairs),1):
        assert 2*V*W*i<=t*t

rng=Random(1052); cases=marks=low=source=0
for _ in range(2000):
    pairs=set((rng.randint(1,25),rng.randint(1,25)) for _ in range(rng.randint(1,150)))
    V=sum(h for h,w in pairs); W=sum(w for h,w in pairs)
    check_pairs(pairs,V,W); cases+=1
for b,limit in [(2,30),(5,20)]:
    for n in range(1,limit+1):
        data=closure(b**n+1)
        if data is None: continue
        roots,ch=data; source+=1
        V=sum(v(p+1,2) for p in ch); W=sum(v(p+1,5) for p in ch)
        assert prod(roots)*prod(p+1 for p in ch)==prod(ch)*2**V*5**W
        for p in roots:
            ts=tree(p,ch)
            for mark in ts:
                H=v(mark+1,b); k=3 if b==2 else 1; g=7-b
                L=1+sum(v(q+1,b) for q in ts if q!=mark)+k*sum(v(q+1,g) for q in ts)
                C,D=affine(p,mark,ch,b)
                assert p==C*b**H-D and 1<=C<=b**(L-1) and 1<=D<2*C
                if H>=2:
                    j=(2*n+H)//(2*H); r=n-j*H
                    N=b**max(r,0)*D**j+b**max(-r,0)*C**j
                    assert N%p==0 and N<=b**(j*L+abs(r)+1)
                    assert H*H<=2*n*L+(2*L+4)*H
                marks+=1
        for H in range(1,24):
            rs=[p for p in roots if p<2**H]; leaves=[next(q for q in tree(p,ch) if not ch[q]) for p in rs]
            pairs=[(v(q+1,2),v(q+1,5)) for q in leaves if v(q+1,5)]
            check_pairs(pairs,V,W); m=len(pairs); K=(H-1)//2
            assert all(h+2*w<=H for h,w in pairs)
            assert m<=K*(H-1-K) and m*m+H*m<=2*H*W and m*m+K*m<=2*K*V
            assert len(rs)-m<=primepi(H)
            assert prod(rs)<=2**(H*(int(primepi(H))+m)); low+=1
assert pow(2,50,125)==124 and pow(2,20,125)!=1
assert all(pow(2,50,p)==p-1 and pow(2,100,p)==1 for p in (41,101))
print(json.dumps(dict(random_pair_sets=cases,admissible_source_controls=source,affine_marks=marks,low_root_cutoffs=low,source_five_cap_modular_checks=6),sort_keys=True))
