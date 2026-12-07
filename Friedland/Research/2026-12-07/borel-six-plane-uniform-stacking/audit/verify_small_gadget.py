"""Exact rational certificate for the arbitrary-a=1 mod4 nu=3 detector."""
from pathlib import Path
import json
import sympy as S

X=S.Matrix([[0,0,1,2,3],[-1,2,0,0,1],[1,-1,0,1,1],[-1,2,2,1,4]])
Y=S.Matrix([[0,1],[1,2],[0,1],[1,-1]])
Z=S.Matrix([[1,0],[0,1],[1,2],[0,1]])
alpha=S.Matrix([1,1,1,1,-1]);t=[1,2,3,4,5]
lam=S.Matrix([[4133816,-3955704,-912705552,124611616,-250762473,96447105,72084996,-35326694,-57868263,19289421,285476768,-136623020,115736526,-38578842,-97804224,22467080]])
expected=[-19289421,77157684,-104399496,-130834528,522204375]
rows=[]
for j in range(4):
    rows += [
      [X[j,i]*Z[j,0]*t[i]**3 for i in range(5)]+[X[j,i]*Z[j,1] for i in range(5)]+[0]*5,
      [X[j,i]*Z[j,0]*t[i]**4 for i in range(5)]+[X[j,i]*Z[j,1]*t[i] for i in range(5)]+[0]*5,
      [X[j,i]*Y[j,0] for i in range(5)]+[0]*5+[X[j,i]*Y[j,1] for i in range(5)],
      [X[j,i]*Y[j,0]*t[i]**2 for i in range(5)]+[0]*5+[X[j,i]*Y[j,1]*t[i]**2 for i in range(5)]
    ]
H=S.Matrix(rows)
assert X*alpha==S.zeros(4,1)
assert lam*H==S.zeros(1,15)
det=int(H[1:,:].det())
assert det!=0
co=[alpha[i]*sum(X[j,i]*Y[j,0]*(lam[4*j+2]+lam[4*j+3]*t[i]**2) for j in range(4)) for i in range(5)]
scale=S.Rational(co[0],expected[0])
assert all(co[i]==scale*expected[i] for i in range(5)) and scale!=0
major=expected[4]*5**4
minor=sum(abs(expected[i])*t[i]**4 for i in range(4))
assert major>minor
# Symbolic arbitrary-u dimensions and expected-rank slack.
u,q=S.symbols('u q',integer=True)
a,h,k=4*u+1,2*u+1,3*u+1
core=S.expand(a*(h*h-k)-2*k*(h-1))
assert core==16*u**3-4*u**2-3*u
assert S.expand((a*q+k)*(a+2*(h+2*q)-2)-a*(h+2*q)**2)==q-core
assert S.expand(h+2*core-(a*(a-2)**2-(a-2))/2)==0
res={'status':'pass','matrix_shape':[16,15],'deleted_row_for_minor':0,'integer_minor_after_column_scaling':det,'minor_factorization':{str(p):int(e) for p,e in S.factorint(det).items()},'X_rank':int(X.rank()),'detector_scale':str(scale),'normalized_detector_coefficients':expected,'dominant_term_at_exponent_4':major,'sum_absolute_other_terms_at_exponent_4':minor,'strict_margin':major-minor,'proof':'For every s>=4, dividing all terms by 5^s only decreases the absolute ratios (i/5)^s for i<5; hence the normalized detector is strictly positive.','symbolic_core_dimension':str(core),'exact_slack':'q-Z','first_full_width':'M_odd'}
Path(__file__).with_name('small_gadget_certificate.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps(res,indent=2))
