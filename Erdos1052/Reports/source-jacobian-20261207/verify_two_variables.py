"""Independent exact coefficient controls for the two-variable paper proofs.

Finite controls are not a proof of the universal statements or an H2 search.
"""
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from math import gcd
from pathlib import Path
import json
import runpy

HERE=Path(__file__).resolve().parent
with redirect_stdout(StringIO()):
    probe=runpy.run_path(str(HERE/'signature_probe.py'))
records=probe['records']


def mul(a,b):
    out={}
    for (i,j),c in a.items():
        for (k,l),d in b.items():
            out[i+k,j+l]=out.get((i+k,j+l),0)+c*d
    return {ij:c for ij,c in out.items() if c}


def evaluate(pol,z,u,dz=0,du=0):
    return sum((c*(i if dz else 1)*(j if du else 1)*
                z**(i-dz)*u**(j-du)
                for (i,j),c in pol.items() if i>=dz and j>=du),Fraction(0))


def at_z_one(pol):
    out={}
    for (i,j),c in pol.items():
        out[j]=out.get(j,0)+c
    return {j:c for j,c in out.items() if c}


def divide_z_one(pol):
    assert not at_z_one(pol)
    du=max(j for i,j in pol)
    dz=max(i for i,j in pol)
    out={}
    for j in range(du+1):
        coeff=[pol.get((i,j),0) for i in range(dz+1)]
        carry=coeff[-1]
        for i in range(dz-1,-1,-1):
            if carry:
                out[i,j]=carry
            carry=coeff[i]+carry
        assert carry==0
    return out


polys={}
Ulog={}
kappa={}
strict_specialization=[]
largest=(Fraction(-1),None)
charged_count=0
for p,r in records.items():
    poly={(0,0):1}
    for q in r['children']:
        poly=mul(poly,polys[q])
    poly={(i+r['h'],j+r['w']):c for (i,j),c in poly.items()}
    poly[0,0]=-1
    polys[p]=poly
    assert evaluate(poly,2,5)==p
    H=sum(records[q]['h'] for q in r['labels'])
    W=sum(records[q]['w'] for q in r['labels'])
    assert max(i for i,j in poly)==H
    assert max(j for i,j in poly)==W
    assert all(sum(c*5**j for (k,j),c in poly.items() if k==i)==v
               for i,v in enumerate(r['polynomial']))
    axis=[sum(c*2**i for (i,k),c in poly.items() if k==j)
          for j in range(W+1)]
    assert axis[-1]>0
    if W:
        charged_count+=1
        content=0
        for c in axis:content=gcd(content,abs(c))
        assert content==1
    Ulog[p]=Fraction(p+1,p)*(r['w']+sum(Ulog[q] for q in r['children']))
    ell=5*evaluate(poly,2,5,du=1)/p
    assert ell==Ulog[p]
    eps=ell-W
    vertex=sum((Fraction(records[q]['w'],q-1) for q in r['labels']),Fraction(0))
    leaf=sum((Fraction(records[q]['w'],q-1)+Fraction(1,4*(q-1))
              for q in r['labels'] if not records[q]['children']),Fraction(0))
    if W:assert 0<eps<2*vertex<2*leaf<Fraction(65,48)
    else:assert eps==vertex==0
    if eps>largest[0]:largest=(eps,p)
    core=poly
    k=0
    while not at_z_one(core):
        core=divide_z_one(core)
        k+=1
    kappa[p]=k
    assert k<=r['multiplicity_one']
    if k<r['multiplicity_one']:
        strict_specialization.append(p)

# A genuine complete chain distinguishes two polynomial rings.
p=20023
assert polys[p]=={(12,1):1,(8,0):-1,(7,0):-1,(6,0):-1,(3,0):-1,(0,0):-1}
assert at_z_one(polys[p])=={1:1,0:-5}
assert kappa[p]==0 and records[p]['multiplicity_one']==1
assert evaluate(polys[p],1,5,dz=1)==36

# Wall's known complete E control is outside H2 (e=4).
a,e,c=18,4,1
R2,R5=(13,37,109),(313,)
D2=set().union(*(records[q]['labels'] for q in R2))
D5=set().union(*(records[q]['labels'] for q in R5))
X=c+sum(records[q]['w'] for q in D2)
Y=sum(records[q]['h'] for q in D5)
points=[]
for z,u in [(Fraction(2),Fraction(5)),(Fraction(3),Fraction(5)),
            (Fraction(2),Fraction(7)),(Fraction(3),Fraction(7))]:
    def excess(roots,variable):
        own='h' if variable=='z' else 'w'
        total=Fraction(0)
        for q in roots:
            P=polys[q]
            L=(z*evaluate(P,z,u,dz=1) if variable=='z'
               else u*evaluate(P,z,u,du=1))/evaluate(P,z,u)
            total+=L-sum(records[v][own] for v in records[q]['labels'])
        return total
    z2,z5=excess(R2,'z'),excess(R5,'z')
    u2,u5=excess(R2,'u'),excess(R5,'u')
    da,de=Fraction(a,z**a+1),Fraction(e,u**e+1)
    J=[[-Y+z2+da,X+u2],[Y+z5,-X+u5+de]]
    det=J[0][0]*J[1][1]-J[0][1]*J[1][0]
    A=z2+da
    identity=-X*(z2+z5+da)-(Y-A)*(u2+u5+de)-u2*(z5+A)
    assert det==identity<0
    assert J[0][0]<0 and J[1][1]<0<J[0][1] and J[1][0]>0
    points.append({'z':str(z),'u':str(u),'determinant':str(det)})

assert 2*(Fraction(5,24)+Fraction(15,32))==Fraction(65,48)
assert -4+Fraction(65,48)+Fraction(1,5)==-Fraction(587,240)
result={
 'status':'PASS','scope':'FINITE_EXACT_CONTROLS_NOT_H2_SEARCH',
 'bivariate_polynomials_checked':len(polys),
 'positive_five_degree_axes_checked':charged_count,
 'coefficient_vs_recursive_U_derivatives':len(polys),
 'largest_single_tree_U_excess_in_probe':{'root':largest[1],'exact':str(largest[0])},
 'specialization_increases_Z_one_multiplicity_roots':strict_specialization,
 'explicit_kappa_vs_k_control':{'root':20023,'kappa':0,'k':1,'F_prime_at_one':36},
 'known_Wall_Jacobian_controls':points,
 'universal_proof_replaced_by_finite_checks':False,
 'new_H2_witnesses':0,'fresh_lean_runs':0
}
HERE.joinpath('verify_two_variables.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
