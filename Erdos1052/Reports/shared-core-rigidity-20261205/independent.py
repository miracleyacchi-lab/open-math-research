"""Independent coefficient recovery via Boolean evaluation/Mobius inversion."""
import itertools,json
from math import prod
from fractions import Fraction
from functools import lru_cache
from sympy import factorint

@lru_cache(None)
def factors(p):
    z=factorint(p+1)
    return int(z.pop(2,0)),int(z.pop(5,0)),tuple((int(x),int(y)) for x,y in z.items())

def closure(roots):
    pending=list(roots);done=set()
    while pending:
        p=pending.pop()
        if p in done: return None
        done.add(p)
        h,w,ch=factors(p)
        if any(k!=1 for q,k in ch):return None
        pending.extend(q for q,k in ch)
    return done

def source(b,n):
    f=factorint(b**n+1); c=int(f.pop(7-b,0))
    if any(k!=1 for k in f.values()):return None
    roots=list(map(int,f));S=closure(roots)
    return None if S is None else (c,roots,S)

def eval_source(b,src,assignment):
    def visit(p):
        if p in assignment:return assignment[p]
        h,w,ch=factors(p)
        return 2**h*5**w*prod(visit(q) for q,k in ch)-1
    return (7-b)**src[0]*prod(visit(p) for p in src[1])

def coeffs(b,src,R):
    f=[eval_source(b,src,{r:(i>>j)&1 for j,r in enumerate(R)}) for i in range(1<<len(R))]
    for j in range(len(R)):
        for i in range(len(f)):
            if i>>j&1:f[i]-=f[i^(1<<j)]
    return f

counts=dict(source_inputs=0,local_sources=0,common_pairs=0,affine_cases=0,affine_threshold=0,multi_cases=0,identity_cases=0,nonexceptional_large_pairs=0,subset_gap_cases=0,coefficient_checks=0)
for b in (2,5):
    srcs={}
    for n in range(1,61):
        counts['source_inputs']+=1;s=source(b,n)
        if s is not None:srcs[n]=s;counts['local_sources']+=1
    for n,m in itertools.combinations(srcs,2):
        u,v=srcs[n],srcs[m];I=u[2]&v[2]
        if not I:continue
        counts['common_pairs']+=1;t=b**(m-n)
        for r in I:
            counts['affine_cases']+=1
            B=-eval_source(b,u,{r:0});A=eval_source(b,u,{r:1})+B
            D=-eval_source(b,v,{r:0});C=eval_source(b,v,{r:1})+D
            assert 0<=B<A and 0<=D<C
            assert A*r-B==b**n+1 and C*r-D==b**m+1
            if C!=t*A:assert (r+1)*(r-1)<b**m+t
            if r*r>=b**m+t+1:
                counts['affine_threshold']+=1;assert C==t*A and D+1==t*(B+1)
        R=sorted(p for p in I if not any((p,1) in factors(q)[2] for q in I))
        f,g=coeffs(b,u,R),coeffs(b,v,R)
        for s,P in ((u,f),(v,g)):
            O=s[2]-I
            # Compute constant outside nodes by descendant reachability, not polynomial traversal.
            K={p for p in O if not (closure([p])&I)}
            M=prod((p+1)//prod(q for q,k in factors(p)[2]) for p in O)
            A=Fraction((7-b)**s[0]*M)*prod((Fraction(p,p+1) for p in K),start=Fraction(1))
            assert A==P[-1]
            B=(7-b)**s[0]*prod(1+(p+1)//prod(q for q,k in factors(p)[2]) for p in O)
            assert sum(map(abs,P))<=B
            counts['coefficient_checks']+=1
        vals=[prod(r for j,r in enumerate(R) if i>>j&1) for i in range(len(f))]
        assert sum(x*y for x,y in zip(f,vals))==b**n+1
        assert sum(x*y for x,y in zip(g,vals))==b**m+1
        P=[y-t*x for x,y in zip(f,g)];P[0]+=t-1
        assert sum(x*y for x,y in zip(P,vals))==0
        counts['multi_cases']+=1
        large=(b==2 and n>=14 and u[0]<=2 and v[0]<=2) or (b==5 and n>=41 and n%8 and m%8)
        exc=b==2 and m-n==1 and len(v[1])==1 and v[0]==0
        if any(P):
            counts['subset_gap_cases']+=1
            if large and not exc:counts['nonexceptional_large_pairs']+=1
            used=sorted(y for x,y in zip(P,vals) if x)
            # Stronger bound by actual l1 norm instead of envelope C.
            assert used[-1]<=(sum(map(abs,P))-1)*used[-2]
        else:
            counts['identity_cases']+=1
            if large:assert exc
print(json.dumps(counts,sort_keys=True,indent=2))
