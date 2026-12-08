"""Exact controls for the all-dimensional proof in FULL_PAIRED_NU3_CAP.md.

Finite checks do not replace the symbolic and incidence proof. No old
artifact is modified; all persistent outputs are beside this script.
"""
from pathlib import Path
import hashlib
import json
import sympy as S

HERE=Path(__file__).resolve().parent
A=S.symbols('a', positive=True)
G=(5*A-128)/9
E=4
lower=[9*A-9*G-5*E-180,2*(5*A-9*G-E-124),
       19*A-27*G-7*E-348,4*(5*A-9*G-E-96),
       21*A-37*G-E-316,6*(5*A-9*G-E-72),
       31*A-55*G-3*E-316]
symbolic=[S.factor(x) for x in lower]
for x in symbolic:
    assert S.diff(x,A)>=0
    assert x.subs(A,257)>=0


def check(a,g):
    rho=(a-3)//2
    assert a%2==1 and a>=257 and g>0 and (g-a)%4==0
    assert rho-1<=g and 9*g<=5*a-128
    eps=0 if (3*a+g)%8==0 else 4
    n=a-eps
    assert (3*n+g)%8==0
    u=(3*n+g)//8
    ell=g-rho+2
    cr=2*rho-rho//2-1
    assert g+eps<=cr
    assert max(3*ell-1,4)<n
    assert n-u>=g>=ell
    assert (5*a-g-eps)//8>=g
    assert n-g>=14
    assert g<2*rho+1
    B=(n-g)//4
    assert n-g==4*B and B<=g<=5*B and (g-B)%2==0
    excess=(g-B)//2
    threes=excess%2
    fives=excess//2
    ones=B-threes-fives
    assert min(ones,threes,fives)>=0
    assert 5*ones+7*threes+9*fives==n
    assert ones+3*threes+5*fives==g
    assert 2*ones+3*threes+4*fives==u
    bounds=[2*n+g+ell+19,2*n+g+2*ell+24,n+g+3*ell+33,
            n+g+4*ell+34,n+5*ell+22,g+6*ell+33,7*ell+15]
    margins=[]
    dq={1:2,2:4,3:5,4:6}
    for k,b in enumerate(bounds,1):
        assert b<=(8-k)*u,(a,g,eps,k,b,(8-k)*u)
        margins.append((8-k)*u-b)
        for q in range((k+1)//2,min(4,k)+1):
            if q<=3:
                independent=(3-q)*n+g+k*ell+k*(8-k)+3*dq[q]+6
                assert independent<=b
            if q==3 and k<=5 or q==4:
                contained=(4-q)*n+k*ell+k*(8-k)+dq[q]+2
                assert contained<=b
    return eps,margins

records=0
minimum=[10**20]*7
padding={0:0,4:0}
first=[]
for a in range(257,100002,2):
    rho=(a-3)//2
    lo=rho-1
    lo+=(a-lo)%4
    hi=(5*a-128)//9
    hi-=(hi-a)%4
    if lo>hi: continue
    cases=range(lo,hi+1,4) if a<=2001 else sorted({lo,hi})
    for g in cases:
        eps,margins=check(a,g)
        records+=1
        padding[eps]+=1
        minimum=[min(x,y) for x,y in zip(minimum,margins)]
        if len(first)<12:first.append({'a':a,'gamma':g,'epsilon':eps,'margins':margins})

# Independently check the sparse-root algebra as polynomial remainders.
t=S.symbols('t')
identities=[]
for a in (17,25,33):
    L=(a+1)//2
    qa=t**a+t-1
    for da,db in ((2,5),(4,7),(5,8)):
        ap=sum((j+1)*t**j for j in range(da+1))
        bp=sum((-1)**j*(j+2)*t**j for j in range(db+1))
        assert S.rem((bp+t**L*ap)*(bp-t**L*ap)-(bp**2-t*(1-t)*ap**2),qa,t)==0
        assert S.Poly(bp**2-t*(1-t)*ap**2,t).degree()<=2*db
        identities.append({'a':a,'degree_A':da,'degree_B':db})

report={'status':'PASS','scope':'Exact arithmetic and algebraic controls only; the uniform geometric theorem is proved in the Markdown source, not inferred from samples.',
        'a_max':100001,'all_admissible_gamma_checked_for_a_le':2001,
        'admissible_parameter_cases':records,'padding_cases':padding,
        'minimum_affine_incidence_margins_by_k_1_to_7':minimum,
        'symbolic_lower_bound_after_cap_and_epsilon4':[str(x) for x in symbolic],
        'first_new_range_cases':first,'sparse_polynomial_identities':identities,
        'proof_sha256':hashlib.sha256((HERE/'FULL_PAIRED_NU3_CAP.md').read_bytes()).hexdigest()}
(HERE/'FULL_CAP_CHECKS.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
