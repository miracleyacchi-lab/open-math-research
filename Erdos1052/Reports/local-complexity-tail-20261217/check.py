from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def smooths(S,k):
    # Direct finite generation, each entry is l+1.
    top=2**(k+1)
    vals=[2**h for h in range(1,k+1)]
    for q in S:
        vals=[v*q**w for v in vals for w in range(k+1) if v*q**w<top]
    return vals

def independent_bin(S,k):
    out=[]
    for w in product(range(k+1), repeat=len(S)):
        u=prod(q**i for q,i in zip(S,w))
        h=max(1,k-(u.bit_length()-1))
        v=u*2**h
        if 2**k<=v<2**(k+1): out.append(v)
    return sorted(out)

def delta(r,m): return Q((2*m+6)*(m+1)**r,2**m)

def path_factor(path): return prod(Q(x+1,x) for x in path)
def check_paths(paths,r,m):
    B=2**m
    assert len(set(sum(paths,[])))==sum(map(len,paths))
    high=[ [x for x in p if x>B] for p in paths ]
    high=[p for p in high if p]
    for path in paths:
        assert all(y>=2*x-1 for x,y in zip(path,path[1:]))
        assert path_factor(path)<=Q(path[0]+1,path[0]-1)
    actual=prod(path_factor(p) for p in high)
    independent=prod(Q(x+1,x) for p in paths for x in p if x>B)
    assert actual==independent
    deficits=sum((Q(2,p[0]+1) for p in high),Q(0))
    assert deficits<=delta(r,m)
    if delta(r,m)<1: assert actual<=1/(1-delta(r,m))

bins=0; tails=0; forests=0
for S in [(),(5,),(3,),(5,7),(3,11),(5,7,11)]:
    r=len(S)
    for k in range(2,19):
        a=sorted(x for x in smooths(S,k) if 2**k<=x<2**(k+1))
        b=independent_bin(S,k)
        assert a==b and len(a)==len(set(a))<= (k+1)**r
        bins+=1
    for m in range(max(2,4*r),19):
        assert Q((m+2)**r,2*(m+1)**r)<=Q(2,3)
        # Compare a partial exact smooth deficit sum with geometric cap.
        vals=smooths(S,19)
        hi=sum((Q(2,z) for z in vals if z>2**m+1),Q(0))
        lo=len([z for z in vals if z<=2**m+1])
        assert hi<=Q(6*(m+1)**r,2**m)
        assert lo<=m*(m+1)**r
        tails+=1
        # Actual prime leaves, disjoint synthetic paths with admissible prime rows.
        used=set(); paths=[]
        for z in sorted(set(vals)):
            x=z-1
            if x in S or x in used or not prime(x): continue
            path=[x];used.add(x)
            for _ in range(2):
                y=next((2**h*x-1 for h in range(1,7) if 2**h*x-1<2**20 and 2**h*x-1 not in used and 2**h*x-1 not in S and prime(2**h*x-1)),None)
                if y is None:break
                path.append(y);used.add(y);x=y
            paths.append(path)
        check_paths(paths,r,m);forests+=1
print('DYADIC_BIN_AGREEMENT',bins)
print('EXACT_DEFICIT_REGRESSIONS',tails)
print('SYNTHETIC_PRIME_FOREST_REGRESSIONS',forests)
for m in [12,16,20,24,32]:print('SOLE_FIVE_DELTA',m,delta(1,m))
print('PASS; no UPN existence claim')
