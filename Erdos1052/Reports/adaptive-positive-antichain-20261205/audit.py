from functools import lru_cache
from itertools import product
from fractions import Fraction as F
from math import prod, gcd
import json
import sympy as s
z=s.Symbol('z')
@lru_cache(None)
def tree(p,b):
    f=s.factorint(p+1); h=int(f.pop(b,0)); w=int(f.pop(7-b,0))
    if any(k!=1 for k in f.values()): raise ValueError
    return (p,h,w,tuple(tree(int(c),b) for c in sorted(f)))
def nodes(t):
    yield t
    for c in t[3]: yield from nodes(c)
@lru_cache(None)
def height(t): return t[1]+sum(height(c) for c in t[3])
@lru_cache(None)
def cross(t): return t[2]+sum(cross(c) for c in t[3])
# state: total degree, real evaluation, antichain residue (unscaled), integer adjusted leading coefficient, polynomial P
@lru_cache(None)
def states(t,b,L):
    p,h,w,ch=t; x=b**L; H=height(t); A=b**h*(7-b)**w
    out=[]
    for cc in product(*(states(c,b,L) for c in ch)):
        J0=sum(v[0] for v in cc); y=A*prod(v[1] for v in cc); DC=sum(v[2] for v in cc)
        C0=A*prod(v[3] for v in cc)
        P0=s.Poly(A,z)
        for v in cc: P0*=v[4]
        j=0
        while y>x**j:
            J=J0+j; l=F(y,x**j)-1; D=max(H-L*J,DC); C=p if J==0 else C0
            P=P0-s.Poly(z**J,z)
            assert l>0 and P.eval(1)==p and P.degree()<=J
            assert F(P.eval(x),x**J)==l
            assert x**J < b**H*(7-b)**cross(t)
            assert D>=0 and D<=H
            assert int(P.nth(0) if J else P.eval(1))==C
            out.append((J,l,D,C,P))
            j+=1
    # no pruning: finite enumeration for these small fixtures
    return tuple(out)
@lru_cache(None)
def cyc(m):
    P=s.Poly(s.cyclotomic_poly(m,z),z); return P,sum(abs(int(c)) for c in P.all_coeffs())
def reserved_floor(t,b,L):
    p,h,w,ch=t; a=int(b==2 and w==0)
    cc=[reserved_floor(c,b,L) for c in ch]; H=h-a+sum(v[0] for v in cc); J,r=divmod(H,L)
    D=max(r,sum(v[2] for v in cc)); M=b**a*(7-b)**w*prod(v[3] for v in cc)
    return H,J,D,M
# all scales use L|n, m=ord_p(b^L), d=phi(m), P polynomial with x=b^L.
C=dict(trees=0,scales=0,states=0,determinants=0,strict_improvement=0,negative_residue_winners=0,greedy_feasible=0)
examples=[]; wins=[]
for b in (2,5):
    for p0 in s.primerange(3,1500):
        p=int(p0)
        if p in (2,5): continue
        o=int(s.n_order(b,p))
        if o%2 or o>160: continue
        try:t=tree(p,b)
        except ValueError:continue
        vs=list(nodes(t)); ps=[v[0] for v in vs]
        if len(ps)!=len(set(ps)) or prod(p+1 for p in ps)>=2*prod(ps):continue
        C['trees']+=1; n=o//2; H=height(t); W=cross(t)
        for L0 in s.divisors(n):
            L=int(L0);q=n//L;x=b**L;m=o//gcd(o,L);Phi,B=cyc(m);d=Phi.degree()
            V=s.Poly.from_dict({(d-i,):int(c)*x**i for i,c in enumerate(Phi.all_coeffs())},z)
            assert V.eval(1)%p==0
            floorH,floorJ,floorD,floorM=reserved_floor(t,b,L)
            old=F(b**(d*floorD)*floorM**d*B**floorJ)
            best=None; beststate=None
            C['scales']+=1
            for J,l,D,A,P in states(t,b,L):
                C['states']+=1
                # leading factor A is integer after removing x^-J.
                bound=F(A**d*B**J,b**(d*(H-D)))
                R=abs(int(s.resultant(V,P))); assert R>0 and R%p==0
                Bval=b**(d*(H-D)); assert R%Bval==0 and (R//Bval)%p==0
                assert R//Bval<=bound and p<=bound
                C['determinants']+=1
                if best is None or bound<best:best,beststate=bound,(J,l,D,A,P)
            assert best<=old
            if best<old:
                C['strict_improvement']+=1
                J,l,D,A,P=beststate
                if H-L*J<0:C['negative_residue_winners']+=1
                # exclude trivial no marks (p itself) for example: this always gives exact p^d, can beat old.
                if J and q>1 and L>1:
                    wins.append((old/best,dict(beta=b,p=p,n=n,L=L,q=q,m=m,H=H,W=W,old=str(old),new=str(best),J=J,D=D,eval=str(l),tree=repr(t))))
            # maximal local j with l>=1, recursively; actual leaves >=3, multipliers >=2
            def greedy(u):
                p,h,w,ch=u; cc=[greedy(c) for c in ch]; y=b**h*(7-b)**w*prod(v[1] for v in cc);j=0
                while y>=2*x**(j+1):j+=1
                J=j+sum(v[0] for v in cc);l=F(y,x**j)-1;D=max(height(u)-L*J,sum(v[2] for v in cc))
                assert 1<=l<2*x-1
                return J,l,D
            gj,gl,gd=greedy(t);assert any(v[:3]==(gj,gl,gd) for v in states(t,b,L)); C['greedy_feasible']+=1
wins.sort(key=lambda a:a[0],reverse=True)
print(json.dumps({'counts':C,'nontrivial_examples': [v for _,v in wins[:8]]},sort_keys=True,indent=2))
