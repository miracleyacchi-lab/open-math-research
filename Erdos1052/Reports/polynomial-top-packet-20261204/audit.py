import json, itertools, random, math
from sympy import Poly, Symbol, isprime, n_order, resultant, Matrix, oo
from fractions import Fraction
x=Symbol('x')
rng=random.Random(105220261204)
counts=dict(prime_evaluations=0,even_order=0,large_h=0,resultants=0,independent_determinants=0,reverse_remainder=0,spacing=0,spacing_dvd=0,paths=0,top_packets=0,thresholds=0,nontrivial_spacing=0,branching_trees=0,marked_path_trees=0,subpower_thresholds=0)
examples=[]
for d in range(1,5):
    for _ in range(160):
        P=Poly(sum(rng.randint(-8,8)*x**j for j in range(1,d))+rng.randint(1,5)*x**d-rng.randint(1,8),x)
        K=max(map(abs,map(int,P.all_coeffs()))); L=K.bit_length()
        for h in range(1,10):
            p=int(P.eval(2**h))
            if p<=2 or not isprime(p): continue
            counts['prime_evaluations']+=1
            if h>=L+1:
                assert P.is_irreducible
                assert 2*p>=2**(d*h)
                counts['large_h']+=1
            o=int(n_order(2,p))
            if o%2: continue
            n=o//2; assert pow(2,n,p)==p-1
            counts['even_order']+=1
            if h>=L+1: assert h*h<=4*n*L+(4*L+4)*h
            A=12*d*L
            assert h*h<=A*A*n and (p.bit_length()-1)**2<=A*A*n
            q,r=divmod(n,h)
            k=q if r*2<=h else q+1
            # Avoid constructing enormous binomials; rebuild only for bounded degree.
            if k<=32 and h>=L+1:
                # In particular include q=0 and both directions of balanced remainder.
                T=Poly(2**r*x**q+1,x) if r*2<=h else Poly(x**(q+1)+2**(h-r),x)
                v=int(resultant(P,T)); assert v and v%p==0
                assert abs(v)<=2**((d+1)*k*L+d*(h//2+1))
                counts['resultants']+=1
                if 2*r>h: counts['reverse_remainder']+=1
                if k<=12:
                    pc=list(map(int,P.all_coeffs())); tc=list(map(int,T.all_coeffs())); size=d+k
                    rows=[([0]*i+pc+[0]*(k-1-i)) for i in range(k)] + [([0]*i+tc+[0]*(d-1-i)) for i in range(d)]
                    assert all(len(row)==size for row in rows)
                    assert abs(int(Matrix(rows).det(method='bareiss')))==abs(v)
                    counts['independent_determinants']+=1
                if len(examples)<10: examples.append([list(map(int,P.all_coeffs())),h,p,n,v])
# Separate finite control of the determinant spacing lemma using constructed congruences.
for _ in range(2500):
    d=rng.randint(1,5); h0=rng.randint(1,24); J=rng.randint(d,20)
    hs=sorted(rng.sample(range(h0,h0+J+1),d+1)); xs=[2**h for h in hs]
    c=rng.randint(1,8); R=rng.randrange(3,200,2)
    # Forcing zero at all sample powers modulo R with a nonzero leading coefficient.
    # Interpolation can only give an odd modulus dividing the Vandermonde multiple.
    Q=Poly(c*x**d+sum(rng.randint(-20,20)*x**i for i in range(d)),x)
    det=math.prod(xs[j]-xs[i] for i in range(d+1) for j in range(i+1,d+1))
    odd_det=math.prod(2**(hs[j]-hs[i])-1 for i in range(d+1) for j in range(i+1,d+1))
    assert det//(det&-det)==odd_det
    assert odd_det < 2**(J*d*(d+1)//2)
    # Take modulus to be the odd part of the gcd of evaluations (non-vacuous).
    g=math.gcd(*(int(Q.eval(t)) for t in xs)); g=abs(g)
    if g:
        g//=g&-g
        assert (c*odd_det)%g==0
        counts['spacing_dvd']+=1
        if g>1: counts['nontrivial_spacing']+=1
    counts['spacing']+=1
# Arbitrary path recursion with unmarked multiplier coefficients >=2 and marked exponent j>=1.
for _ in range(3000):
    n=rng.randint(1,10); js=[rng.randrange(4) for _ in range(n)]; js[-1]=rng.randint(1,3)
    mult=[rng.randint(1 if j else 2,12) for j in js]; bottom=rng.randint(1,16)
    pol=Poly(bottom,x)
    H=rng.randrange(1,10); val=bottom
    for c,j in reversed(list(zip(mult,js))):
        pol=Poly(c*x**j*pol.as_expr()-1,x); val=c*(2**H)**j*val-1
    assert pol.eval(2**H)==val and pol.degree()==sum(js) and pol.LC()>0 and pol.eval(0)<0
    assert max(map(abs,map(int,pol.all_coeffs())))<=(n+1)*bottom*math.prod(mult)
    counts['paths']+=1
# Arbitrary branching, several free marks, and positive-root criterion by exact Sturm counts.
for _ in range(400):
    n=rng.randint(1,9); children=[[] for i in range(n)]
    for v in range(1,n): children[rng.randrange(v)].append(v)
    js=[rng.randrange(3) if rng.randrange(2) else 0 for i in range(n)]
    if not any(js):js[rng.randrange(n)]=1
    residual=[rng.randrange(3) if j else rng.randrange(1,4) for j in js]
    ws=[rng.randrange(2) for i in range(n)]; H=rng.randint(2,5)
    def tree(v):
        A=2**residual[v]*5**ws[v]; ch=[tree(w) for w in children[v]]
        P=Poly(A*x**js[v]*math.prod((p.as_expr() for p,z in ch))-1,x)
        val=A*2**(js[v]*H)*math.prod(z for p,z in ch)-1
        assert P.eval(2**H)==val and val>0
        return P,val
    P,val=tree(0); D=sum(js); B=sum(residual)+3*sum(ws)
    assert P.degree()==D and P.LC()>0
    assert sum(map(abs,map(int,P.all_coeffs())))<=2**(2*B+D)
    assert P.count_roots(0,oo)>=1
    counts['branching_trees']+=1
    # All marked nodes on one root-to-deepest path implies constant < 0.
    marked={i for i,j in enumerate(js) if j}
    def path(v,anc):
        here=anc|{v}
        return marked<=here or any(path(w,here) for w in children[v])
    if path(0,set()):
        assert P.eval(0)<0
        counts['marked_path_trees']+=1
# Real ordinary top roots with squarefree ordinary source; exact order and top mass.
from sympy import factorint, cyclotomic_poly, totient
for a in range(1,66):
    source=2**a+1; fac=factorint(source)
    if fac.get(5,0)>2 or any(j!=1 for p,j in fac.items() if p!=5): continue
    C=int(cyclotomic_poly(2*a,x).subs(x,2)); f=factorint(C)
    b=a&-a; u=a//b; k=len(factorint(u)); D=b*int(totient(u)); R=math.prod(int(p) for p in f if p!=5)
    assert (u*u)<=int(totient(u))**2*(2*k+1)
    assert R*128>2**D
    for p in f:
        if p!=5: assert int(n_order(2,p))==2*a
    counts['top_packets']+=1
for _ in range(3000):
    D=rng.randint(1,10); L=rng.randint(1,10); T=rng.randint(1,15); m=rng.randint(1,10)
    A=12*D*L; V=D*(D+1)//2; B0=(D+1)*L; U=m*T*D*A*A*V
    j0=max(16,2*(B0+L+V+1),1024*U*U)
    j=j0+rng.randrange(100); J=(j-B0-L)//V
    assert J>=1 and 2*V*J>=j
    assert j*j>=64*(m*T*D*A)**2*(2*j+1)
    assert j>=768*U*U
    counts['thresholds']+=1
    q=rng.randint(1,12); j0q=max(16,2*q*(L+V+1),1024*(q*U)**2)
    j=j0q+rng.randrange(100); J=(j-q*L)//(q*V)
    assert J>=1 and 2*q*V*J>=j
    assert j>=768*(q*U)**2
    counts['subpower_thresholds']+=1
# Actual failure of removing the positive-real-root condition (P=x²+1 at x=4).
assert resultant(x*x+1,x*x+1,x)==0 and isprime(17) and (2**4+1)%17==0
print(json.dumps({'counts':counts,'small_resultant_examples':examples,'negative_control':'P=x^2+1,h=2,p=17,n=4; zero resultant without positive root'},indent=2))
