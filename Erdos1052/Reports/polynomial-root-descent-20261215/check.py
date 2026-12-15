from itertools import product
from math import prod
from fractions import Fraction
import sympy as s
T,U,V=s.symbols('T U V')

def val(n,p):
    assert n
    k=0
    while n%p==0:n//=p;k+=1
    return k

def poly(v):return s.Poly(v,T)
def sylvester_det(f,g):
    # Independent exact determinant using rational Gaussian elimination,
    # not SymPy's resultant or determinant.
    f,g=poly(f),poly(g);a=list(map(Fraction,f.all_coeffs()));b=list(map(Fraction,g.all_coeffs()))
    m,n=f.degree(),g.degree()
    if m<0 or n<0: return 0
    mat=[([Fraction(0)]*j+a+[Fraction(0)]*(n-1-j)) for j in range(n)]
    mat+= [([Fraction(0)]*j+b+[Fraction(0)]*(m-1-j)) for j in range(m)]
    ans=Fraction(1)
    for i in range(m+n):
        pivot=next((j for j in range(i,m+n) if mat[j][i]),None)
        if pivot is None:return 0
        if pivot!=i:mat[i],mat[pivot]=mat[pivot],mat[i];ans=-ans
        p=mat[i][i];ans*=p
        for j in range(i+1,m+n):
            r=mat[j][i]/p
            for k in range(i+1,m+n):mat[j][k]-=r*mat[i][k]
            mat[j][i]=0
    assert ans.denominator==1
    return int(ans)

def R(f,g):return s.resultant(f-U,g-V,T)

# Different polynomial profiles including nonmonic, negative coefficients,
# multiple degrees, repeated factors, branch-generated expressions.
fs=[3*(T+2),3*T,3*(T-1)*(2*T+1),3*(20*T*(T+2)-1),
    3*((2*T-1)*(8*T+3)*5-1),3*(T**3+2*T+1)]
gs=[626*T,626*(T+4),626*(8*T*(T-1)-1),
    626*(T+2)**2,626*(5*(T*T-1)*(T-3)-1),626*(T**3-T+5)]
counts=[0,0,0,0]
for f,g in product(fs,gs):
    rel=R(f,g)
    P=s.Poly(rel.subs({U:1,V:T+1}),T)
    Q=s.Poly(rel.subs({U:T+1,V:1}),T)
    # Resultants can be computed with opposite row orientation by some
    # implementations when swapping input degrees: degree/nonzero/divisibility unaffected.
    assert P.degree()==poly(f).degree() and Q.degree()==poly(g).degree()
    counts[0]+=1
    for x,y in product([-3,0,1,4,9],repeat=2):
        rr=int(rel.subs({U:x,V:y}))
        independent=sylvester_det(f-x,g-y)
        assert abs(rr)==abs(independent)
        counts[1]+=1
    for z in [-3,0,1,3,7]:
        fz,gz=int(f.subs(T,z)),int(g.subs(T,z))
        assert rel.subs({U:fz,V:gz})==0
        for m in [4,8,25,125,200]:
            for j,k in [(1,-1),(0,2),(-2,3)]:
                assert int(rel.subs({U:fz+j*m,V:gz+k*m}))%m==0
                counts[2]+=1
        # Force source specialization modulo available power.
        for p,A,other,spec in [(2,fz,gz,P),(5,gz,fz,Q)]:
            assert A!=1
            m=p**min(8,val(A-1,p))
            assert int(spec.eval(other-1))%m==0
            counts[3]+=1
print('nonzero specialization pairs, independent determinants, residue lifts, specialized divisibility',*counts)

# Branching above arbitrary middle words, unequal top shapes
n=0
for word in product([2,8,20,50],repeat=4):
    M,W=1,0
    for a in word:M,W=M*a,a*W+1
    p=[7,13,19,31]
    holes=[M*x-W for x in p]
    # binary and five top trees have different shape and coefficients, synthetic.
    F=3*(8*((2*T-1)*(20*T-1))-1)
    G=626*(50*T-1)*(2*T-1)
    Factual=3*(8*((2*holes[0]-1)*(20*holes[1]-1))-1)
    Gactual=626*(50*holes[2]-1)*(2*holes[3]-1)
    assert (Factual-int(F.subs(T,-W)))%M==0
    assert (Gactual-int(G.subs(T,-W)))%M==0
    rel=R(F,G)
    assert int(rel.subs({U:Factual,V:Gactual}))%M==0
    n+=1
print('mixed middle words with different branching top shapes',n)

# Proportional groups of independently chosen residues; roots may be nonunits
# (overcount synthetic, no division required).
n=0
for r,t in product(range(1,4),repeat=2):
  for j in range(1,5):
    for m in [8,25,200,625]:
      for v in [-3,0,1,7]:
        z=[v+3*i for i in range(j)]
        b=[r*(i+1) for i in range(j)];c=[t*(i+1) for i in range(j)]
        A,B=3,626
        x=A*prod(k**d for k,d in zip(z,b))+2*m
        y=B*prod(k**d for k,d in zip(z,c))-3*m
        assert (B**r*x**t-A**t*y**r)%m==0
        n+=1
print('independent proportional residue group controls',n)

# Exceptional evaluation size and coefficient bookkeeping.
n=0
for d in range(1,5):
 for base in [2,5]:
  for exp in range(1,8):
   f=s.Poly((T-base**exp)*(T+7)**(d-1),T)
   B=max(2,max(abs(int(c)) for c in f.all_coeffs()))
   assert f.eval(base**exp)==0 and base**exp<=B+1
   assert exp<=(B+1).bit_length()
   n+=1
print('exceptional polynomial-zero size controls',n)
assert 35**2>20**2*3 and 1200>19*4*7*2

# Elementary cap for shift profiles: pB-pF==d mod 2^h.
# Use half of five numerator directly, not its doubled form.
n=0
for e,a,d in product(range(4,101,8),range(5,32,2),range(-32,33,2)):
    z=313*(2**a+1)-3*((5**e+1)//2)-939*d
    assert z%16==(14-11*d)%16
    if d%16!=10:assert val(z,2)<=3
    if d==2:assert val(z,2)==3
    n+=1
print('elementary shifted-root mod16 controls',n)
from math import factorial
n=0
for b,c,step in product(range(1,5),range(1,5),[1,2,7,15]):
    offs=[step*i for i in range(b+c)]
    Delta=max(1,max(offs));D=max(b,c)
    F=3*prod(T+k for k in offs[:b]);G=626*prod(T+k for k in offs[b:])
    rel=R(F,G)
    P=s.Poly(rel.subs({U:1,V:T+1}),T)
    Q=s.Poly(rel.subs({U:T+1,V:1}),T)
    Bstar=factorial(2*D)*((3+626+3)*(1+Delta)**D)**(2*D)
    B=max(2,*map(abs,map(int,P.all_coeffs())),*map(abs,map(int,Q.all_coeffs())))
    assert B<=Bstar
    E=(Bstar+1).bit_length();H=2*(2*B).bit_length()+2
    assert H<=6*E
    K=1200*D**2*(35*D)**6*5**D*H+B.bit_length()
    CD=7200*D**2*(35*D)**6*5**D+1
    assert K<=CD*E
    n+=1
print('root-diameter coefficient and rounding controls',n)
# Exact factorization identity and rational size estimates underlying real
# log separation: arbitrary distinct synthetic terminal roots, not UPNs.
n=0
for b,c,z,step in product(range(1,5),range(1,5),[3,13,101],[1,2,11]):
    B=[z+i*step for i in range(b)]
    F=[z+(b+i)*step for i in range(c)]
    Delta=max(B+F)-z
    a2=3*prod(B)-1;e5=626*prod(F)-1
    ratio=Fraction(626**b*a2**c,3**c*e5**b)
    corrected=Fraction(626**b*(a2+1)**c,3**c*(e5+1)**b)
    assert corrected==Fraction(prod(B)**c,prod(F)**b)
    assert Fraction(z,z+Delta)**(b*c)<=corrected<=Fraction(z+Delta,z)**(b*c)
    assert Fraction(1,a2)<=Fraction(2,z) and Fraction(1,e5)<=Fraction(2,z)
    assert ratio==corrected*Fraction(a2,a2+1)**c*Fraction(e5+1,e5)**b
    n+=1
# Squared exact coefficient comparison avoids rounding: 1.4*30^6*3^4.5*2 < 10^12
assert 14**2*30**12*3**9*4 < (10*10**12)**2
print('real-log separation rational-identity controls',n)
print('PASS')
