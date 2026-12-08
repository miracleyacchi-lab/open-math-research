"""Independent exact arithmetic regression: no global H2 solving claim."""
from itertools import product
from math import gcd,lcm,isqrt
from collections import Counter
import json
from sympy import Poly, symbols, resultant

counts=Counter()
x=symbols('x')

def ceil_log(b,m):
    k=0
    while m>1:
        m=(m+b-1)//b
        k+=1
    return k

def dep(b,A,D):
    if A==D: return True
    m,d=max(A,D),min(A,D)
    if d!=1: return False # only called for coprime A,D
    while m>1 and m%b==0: m//=b
    return m==1

rows=[]
for b,n,K in product((2,5,7),range(1,25),range(1,4)):
    S=b**n+1; G=1; H=1
    for A,D in product(range(1,b**(K-1)+1),repeat=2):
        if gcd(A,D)!=1 or dep(b,A,D): continue
        g=gcd(S,abs(A**(2*n)-D**(2*n)))
        G=lcm(G,g)
        # Periodic power search, directly over divisors rather than an LCM of residues.
        if g>1:
            r=1; h0=0
            while True:
                H=lcm(H,gcd(g,A*r-D))
                h0+=1; r=r*b%g
                if r==1: break
                assert h0<2*n
    assert S%G==0 and G%H==0
    rows.append([b,n,K,G,H]); counts['gcd_cutoffs']+=1
    if G!=H: counts['strict_residue_refinements']+=1

# Verify independent direct-nearest-residue construction and Sylvester bound.
polys=[x-3,2*x-5,x*x-x-1,x*x-2*x-1,2*x*x-3*x-1,x**3-x-1,x**2-2,x**2-5,x-1]
for b,n,h,f in product((2,5,7),range(1,19),range(1,11),polys):
    F=Poly(f,x); d=F.degree(); S=b**n+1; H=sum(abs(int(c)) for c in F.all_coeffs())
    g=gcd(S,abs(int(F.eval(b**h))))
    if g<=1: continue
    L=1+ceil_log(b,H); K=max(1,isqrt(d*n//L))
    while K*K*L<d*n: K+=1
    # Direct search for the closest multiple; independent of bucket construction.
    _,q,t,r=min((abs(i*h-((2*i*h+n)//(2*n))*n),i,(2*i*h+n)//(2*n),i*h-((2*i*h+n)//(2*n))*n) for i in range(1,K+1))
    assert abs(r)<=(n+K-1)//K
    Q=x**q-(-1)**(t%2)*b**r if r>=0 else b**(-r)*x**q-(-1)**(t%2)
    res=int(resultant(F.as_expr(),Q,x))
    assert res%g==0
    if not res:
        counts['dependent_resultants_skipped']+=1
        continue
    assert abs(res)<=H**q*(1+b**abs(r))**d
    B=K*L+d*((n+K-1)//K+1)
    assert abs(res)<=b**B
    z=B-L-2*d
    assert z<=0 or z*z<=4*d*n*L
    counts['nonzero_resultants']+=1

# Polynomial-tree encoding: signed offsets and several marks, all integer operations.
# Star with two children; mark any subset, possibly with j=2.
for b,other in ((2,5),(5,2)):
  for scale,j0,j1,j2,d0,d1,d2,w in product(range(1,5),range(3),range(3),range(3),range(-2,3),range(-2,3),range(-2,3),range(2)):
    js=(j0,j1,j2); ds=(d0,d1,d2); hs=[j*scale+d for j,d in zip(js,ds)]
    ws=(w,1,1) if b==5 else (w,0,0)
    if min(hs)<0: continue
    ms=[b**h*other**v for h,v in zip(hs,ws)]
    if any(m%2 or m<2 for m in ms): continue
    # coefficients as numerator polynomials; denominator b^e_i
    es=[max(0,-d) for d in ds]
    coeff=[b**(d+e)*other**v for d,e,v in zip(ds,es,ws)]
    a=coeff[1]*x**j1-b**es[1]; c=coeff[2]*x**j2-b**es[2]
    P=Poly(coeff[0]*x**j0*a*c-b**sum(es),x)
    label=ms[0]*(ms[1]-1)*(ms[2]-1)-1
    if label<=0: continue
    B=sum(abs(d)+v for d,v in zip(ds,ws)); D=sum(js)
    assert int(P.eval(b**scale))==b**sum(es)*label
    assert P.degree()==D and sum(abs(int(v)) for v in P.all_coeffs())<=b**(4*B+D)
    counts['template_polynomial_encodings']+=1
print(json.dumps({'counts':dict(sorted(counts.items())),'gcd_cutoff_rows':rows},sort_keys=True,indent=2))
