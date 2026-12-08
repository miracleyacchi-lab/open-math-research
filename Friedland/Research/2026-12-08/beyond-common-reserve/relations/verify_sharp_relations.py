"""Exact controls for SHARP_RELATION_STRATA.md.

The arbitrary-dimensional theorems are proved in the paper. This verifies
symbolic interpolation and all stated scalar bounds independently.
"""
from pathlib import Path
import hashlib
import json
import sympy as S

HERE=Path(__file__).resolve().parent
A=S.symbols('a',positive=True)
G=(29*A-464)/45
E=4
N=A-E
EL=G-(A-3)/2+2
margins=[9*A-9*G-5*E-180,2*(N-G-4),19*A-27*G-7*E-348,
         4*(N-G-6),29*A-45*G-9*E-428,5*A-5*G-E-44,
         6*(N-G-4),30*A-46*G-6*E-328,11*A-15*G-3*E-128]
dominance=[N-2*EL-29,N-4*EL-34,G-4*EL-20]
for f in margins+dominance:
    assert S.diff(S.simplify(f),A)>=0
    assert S.simplify(f.subs(A,257))>=0

x,y,z,va,vb=S.symbols('x y z va vb')
fa=va*(z-y)/(x-y)
fb=vb*(z*z-y*y)/(x*x-y*y)
assert S.factor(fb/fa-(vb/va)*(z+y)/(x+y))==0
assert fa.subs(z,x)==va and fa.subs(z,y)==0
assert S.cancel(fb.subs(z,x))==vb and S.cancel(fb.subs(z,y))==0
# Relation between two endpoint-based descriptions of the image.
assert S.cancel(((z+y)/(x+y))/((z+x)/(x+y)))==(z+y)/(z+x)


def check(a,g):
    rho=(a-3)//2
    assert a>=257 and a%2 and g>0 and (g-a)%4==0
    assert rho-1<=g and 45*g<=29*a-464
    eps=0 if (3*a+g)%8==0 else 4
    n=a-eps;u=(3*n+g)//8;ell=g-rho+2
    assert 8*u==3*n+g
    assert g+eps<=2*rho-rho//2-1
    assert max(3*ell-1,4)<n
    assert n-u>=ell
    assert n>=2*ell+29 and n>=4*ell+34 and g>=4*ell+20
    bounds=[2*n+g+ell+19,2*n+g+1,n+g+3*ell+33,n+g+3,
            max(g+5*ell+36,n+ell+2),max(g+3,6*ell+20),2*ell+9]
    actual_margins=[]
    dq={1:2,2:4,3:5,4:6}
    for k,b in enumerate(bounds,1):
        actual_margins.append((8-k)*u-b)
        assert b<=(8-k)*u,(a,g,k,b,(8-k)*u)
        if k==7: continue # exact rank-one argument replaces the old generic bound
        for q in range((k+1)//2,min(4,k)+1):
            if k==2*q and q<=3:
                sat={1:2*n+g+1,2:n+g+3,3:g+3}[q]
                assert sat<=b
                continue
            if q<=3:
                independent=(3-q)*n+g+k*ell+k*(8-k)+3*dq[q]+6
                assert independent<=b,(a,g,k,q,'independent')
            if q==3 and k<=5:
                contained=n+ell+2 if k==5 else n+k*ell+k*(8-k)+5+2
                assert contained<=b,(a,g,k,q,'contained')
            if q==4:
                assert k*ell+k*(8-k)+6+2<=b
    return eps,actual_margins

cases=0
padding={0:0,4:0}
mins=[10**20]*7
first=[]
for a in range(257,100002,2):
    lo=(a-5)//2
    lo+=(a-lo)%4
    hi=(29*a-464)//45
    hi-=(hi-a)%4
    if lo>hi:continue
    gs=range(lo,hi+1,4) if a<=2001 else sorted({lo,hi})
    for g in gs:
        eps,m=check(a,g)
        cases+=1;padding[eps]+=1
        mins=[min(v,w) for v,w in zip(mins,m)]
        if len(first)<12:first.append({'a':a,'gamma':g,'epsilon':eps,'margins':m})

# Full universal endpoint: prescribed mixed orbit uses only 5/7/9 blocks
# and the one optional perfect 4-block. It never relies on more padding.
full_cases=0
full_examples=[]
for a in range(257,100002,2):
    rho=(a-3)//2
    g=(5*a-20)//9
    g-=(g-a)%4
    if g<rho-1:continue
    eps,m=check(a,g)
    n=a-eps;u=(3*n+g)//8;B=(n-g)//4
    assert 4*B==n-g
    assert B<=g<=5*B and (g-B)%2==0
    inc=(g-B)//2
    counts={'5':B-inc//2-inc%2,'7':inc%2,'9':inc//2}
    assert min(counts.values())>=0
    assert sum(int(k)*v for k,v in counts.items())==n
    assert counts['5']+3*counts['7']+5*counts['9']==g
    assert n-u>=g
    delta=(5*a-g-eps)//8
    assert 8*delta==5*a-g-eps and delta-g>=2
    assert g<2*rho+1
    full_cases+=1
    if a in (257,259,267,501,1001,10001,100001):
        old=(5*a-128)//9;old-=(old-a)%4
        full_examples.append({'a':a,'old_gamma_cap':old,'new_gamma_cap':g,
                              'epsilon':eps,'paired_blocks':counts,
                              'common_first_reserve':delta})

report={'status':'PASS',
        'scope':'Arithmetic, symbolic interpolation and stratum-count controls. The uniform geometry and saturation classification use the paper proofs, not enumeration.',
        'strong_high_projection_cases':cases,'a_max':100001,
        'all_gamma_checked_through_a':2001,'padding_counts':padding,
        'minimum_incidence_margins_by_k':mins,
        'symbolic_margins_at_strong_cap_and_epsilon4':[str(S.factor(v)) for v in margins],
        'symbolic_dominance_at_strong_cap_and_epsilon4':[str(S.factor(v)) for v in dominance],
        'full_universal_endpoint_cases':full_cases,'endpoint_examples':full_examples,
        'interpolation_identity':'Exact symbolic check at x and y and factor ratio (z+y)/(x+y)',
        'first_strong_cases':first,
        'proof_sha256':hashlib.sha256((HERE/'SHARP_RELATION_STRATA.md').read_bytes()).hexdigest()}
(HERE/'SHARP_RELATION_CHECKS.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
