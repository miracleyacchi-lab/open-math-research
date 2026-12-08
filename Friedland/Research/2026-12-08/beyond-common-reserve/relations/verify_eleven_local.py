"""Exact certificates for ELEVEN_LOCAL_COLUMN_THEOREM.md.

The support minors and polynomial identities prove their uniform claims;
no finite exponent sample is substituted for generalized Vandermonde.
"""
from pathlib import Path
import hashlib
from fractions import Fraction as F
from itertools import combinations,product
import json
import sympy as S
X=S.zeros(5,11)
for j in range(5):
    for i in (2*j,2*j+1,2*j+2): X[j,i]=1
circuits=[]
ends={1:[1,2],2:[4],3:[6],4:[8],5:[10,11]}
supports=[(1,2),(10,11)]
for lo in range(1,6):
 for hi in range(lo+1,6):
  for p,q in product(ends[lo],ends[hi]):
   supports.append(tuple(sorted([p,q]+[2*j+1 for j in range(lo,hi)])))
for supp in sorted(set(supports),key=lambda x:(len(x),x)):
    ns=X[:,[i-1 for i in supp]].nullspace()
    assert len(ns)==1 and all(ns[0])
    vec=ns[0]
    circuits.append({'support':supp,'values':[int(v/vec[0]) for v in vec]})

def det3(M):
    return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
def row(i):
    j=(i-1)//2
    v=F(1,2**j) if i%2 else F(-3,2**(j+1))
    w=F(1,2**(2*j)) if i%2 else F(-5,2**(2*j+2))
    t=2**i
    return [v,t**3*w,t**2*w]
def poly(rows):
    out={}
    for p,i in enumerate(rows):
        m=[row(j) for j in rows if j!=i]
        c=(-1)**(p+1)*row(i)[0]*det3(m)
        if c:out[i]=c
    return out
patterns=[(2,2),(3,2),(4,2),(3,3),(2,2,2),(5,2),(4,3),(3,2,2)]
records=[]
for pat in patterns:
 found=None
 for cs in product(circuits,repeat=len(pat)):
    supps=[c['support'] for c in cs]
    if any(len(s)<r for s,r in zip(supps,pat)):continue
    union=set().union(*map(set,supps))
    if len(union)!=sum(map(len,supps)) or len(union)>7:continue
    comp=sorted(set(range(1,12))-union)
    for rows in combinations(comp,4):
        pp=poly(rows)
        if pp:
            d=max(pp); lead=abs(pp[d]); ratio=sum(abs(c) for j,c in pp.items() if j<d)/lead
            assert 2**16>ratio
            found={'pattern':pat,'groups':cs,'complement_minor_rows':rows,
                   'determinant_coefficients':{str(j):str(c) for j,c in sorted(pp.items())},
                   'leading_coefficient_bound_ratio':str(ratio)}
            break
    if found:break
 assert found,pat
 records.append(found)

# Reconstruct every displayed four-row determinant independently in SymPy.
z,q,x=S.symbols('z q x',nonzero=True)
rowsC=[]
for i in range(1,12):
    vi,di3w,di2w=row(i)
    rowsC.append([S.Rational(vi.numerator,vi.denominator),
                  S.Rational(vi.numerator,vi.denominator)*z**i,
                  S.Rational(di3w.numerator,di3w.denominator),
                  S.Rational(di2w.numerator,di2w.denominator)])
C=S.Matrix(rowsC)
for rec in records:
    rr=[i-1 for i in rec['complement_minor_rows']]
    actual=S.expand(C[rr,:].det())
    specified=sum(S.Rational(v)*z**int(k) for k,v in rec['determinant_coefficients'].items())
    assert S.expand(actual-specified)==0
# Single repeated groups: six and seven nonzero support coordinates.
a6=S.Matrix([1 if i%4==0 else -1 if i%4==2 else 0 for i in range(11)])
a7=S.Matrix([1,0,-1,0,1,0,-1,0,1,1,-2])
assert X*a6==S.zeros(5,1) and X*a7==S.zeros(5,1)
even_minor=-292950*z**2*(z-1)*(z+1)*(z*z-32)*(z*z-8)
assert S.expand(C[[1,3,5,7],:].det()-even_minor)==0
# Exact hyperplane normal valid for all q=2^n and z=2^L.
beta=[S.Rational(1,2),z*z/2,S.Integer(16),S.Integer(4)]
pol=S.Poly(S.prod(x-b for b in beta),x)
cc=[pol.nth(j) for j in range(5)]
normal=[]
for i in range(1,12):
    j=(i-1)//2
    normal.append(q*(cc[j] if j<5 else 0)+(cc[j-1] if j>0 else 0)/q
                  if i%2 else cc[j])
assert all(S.expand(v)==0 for v in S.Matrix([normal])*C)
assert cc[4]==1 and S.factor(cc[0])!=0
# Check that the support cases exhaust all multi-repeated partitions of seven.
def partitions(n,maximum=None):
    if n==0:
        yield ()
        return
    if maximum is None:maximum=n
    for v in range(min(n,maximum),0,-1):
        for rest in partitions(n-v,v):yield (v,)+rest
ps=list(partitions(7))
covered={tuple(rec['pattern']) for rec in records}
for part in ps:
    repeated=tuple(v for v in part if v>1)
    assert len(repeated)<=1 or repeated in covered,part
HERE=Path(__file__).resolve().parent
proof=HERE/'ELEVEN_LOCAL_COLUMN_THEOREM.md'
report={'status':'PASS','L_min':16,'support_patterns':records,
        'single_repeated_supports':{'six':[(i+1,int(v)) for i,v in enumerate(a6) if v],
                                    'seven':[(i+1,int(v)) for i,v in enumerate(a7) if v]},
        'even_minor':str(even_minor),
        'normal_identity':'All four entries of normal(q,z) C(z) vanish identically; last even entry is 1, first odd entry q*c0 with c0 nonzero.',
        'integer_partitions_of_7_checked':len(ps),
        'maximum_leading_bound_ratio':str(max(F(rec['leading_coefficient_bound_ratio']) for rec in records)),
        'scope':'Uniform symbolic/support certificate for the local eleven-slice receiver. It does not establish a global allocation or the full Friedland parent.',
        'proof_sha256':hashlib.sha256(proof.read_bytes()).hexdigest()}
(HERE/'ELEVEN_LOCAL_CHECKS.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'support_patterns':len(records),
                  'L_min':report['L_min'],'partitions':len(ps),
                  'maximum_leading_bound_ratio':report['maximum_leading_bound_ratio'],
                  'proof_sha256':report['proof_sha256']},indent=2))

