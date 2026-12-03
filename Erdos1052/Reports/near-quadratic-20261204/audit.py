#!/usr/bin/env python3
"""Exact regression of the paired-multiplier identities.
All large q,k,L data below are synthetic congruence controls, NOT H2 solutions.
The Gaudron/Subspace theorems are mathematical inputs, not tested numerically.
"""
from math import gcd
from fractions import Fraction
import json

A=10**320
assert 20**236*8*30*41**2 < A

def lift_index(r,mmax):
    """Use the signed charged factor modulo 5^(m+1)."""
    chi=1 if r==1 else -1
    x=r; mod=8; out={0:r}
    for m in range(1,mmax+1):
        p=5**(m+1)
        candidates=[]
        for j in range(5):
            y=x+j*mod
            z=pow(2,(y-1)//2,p)
            if (2*z*z+2*chi*z+6)%p==0:
                candidates.append(y)
        assert len(candidates)==1
        x=candidates[0];mod*=5;out[m]=x
    return out

def vp(n):
    assert n!=0
    n=abs(n);w=0
    while n%5==0:n//=5;w+=1
    return w

def root_lift(r,m):
    """Simple quadratic Hensel lift of z^2+chi*z+3=0."""
    chi=1 if r==1 else -1
    z=1 if r==1 else 2
    P=5
    assert (z*z+chi*z+3)%P==0 and (2*z+chi)%5!=0
    for i in range(1,m):
        choices=[z+j*P for j in range(5) if ((z+j*P)**2+chi*(z+j*P)+3)%(5*P)==0]
        assert len(choices)==1
        z=choices[0];P*=5
    return z

# Reproduce both initial exceptional classes and the congruences at increasing precision.
M=100
xs={r:lift_index(r,M) for r in (1,3)}
assert xs[1][4]==3649 and xs[3][4]==67
n=0; normalized=0; norm_controls=0; inequalities=0
samples=[]
for r in (1,3):
    chi=1 if r==1 else -1
    for m in range(4,M+1,2):
        P=5**m; zstar=root_lift(r,m+1)
        for j in (0,1,2,7):
            q=xs[r][m]+8*P*j
            assert q>3 and q%8==r and gcd(q,10)==1
            z=pow(2,(q-1)//2,5*P)
            assert z==zstar
            N=(2*z*z-2*chi*z+1)%P
            Nstar=(-5-4*chi*zstar)%P
            assert N==Nstar
            l0=(-pow(6*q,-1,P))%P
            assert l0>0 and l0%5
            for eps in (1,-1):
                Gamma=(eps*Nstar-1)%P
                k0=(Gamma*pow(12*q,-1,P))%P
                # Deliberately include common divisors, so primitivity is not assumed.
                for d in (1,7,11):
                    k=k0+P*((-k0*pow(P,-1,d))%d if d>1 else 0)
                    if k==0:k+=d*P
                    L=l0+P*((-l0*pow(P,-1,d))%d if d>1 else 0)
                    if L==0:L+=d*P
                    # Make the child product a 5-unit without changing congruence or divisibility by d.
                    J=(6*q*L+1)//P
                    assert P*J==6*q*L+1
                    while J%5==0:
                        L+=d*P;J+=6*q*d
                    assert J%6==1 and J%5 and k%d==L%d==0
                    assert (eps*N-(1+12*k*q))%P==0
                    xi=(-Gamma*pow(2,-1,P))%P
                    assert (k-xi*L)%P==0
                    g=gcd(k,L);K=k//g;l=L//g
                    assert g%5 and gcd(K,l)==1 and (K-xi*l)%P==0 and l%5
                    F=(k*k-4*k*L+15*L*L) if eps==1 else (k*k+2*k*L+12*L*L)
                    assert F>0 and F%P==0
                    # Also verify the quadratic-field norm identity from its two coefficients.
                    aa=3 if eps==1 else -2
                    bb=2*chi if eps==1 else -2*chi
                    c0=k-aa*L;c1=-bb*L
                    assert F==c0*c0-chi*c0*c1+3*c1*c1
                    Mpair=(6*q*k+1)*J
                    assert Fraction(k*L,P)<Fraction(Mpair,36*q*q)
                    assert Fraction(K*l,P)<Fraction(Mpair,36*g*g*q*q)
                    n+=1;normalized+=1;norm_controls+=1;inequalities+=2
        if m in (4,10,20,50,100):samples.append([r,m,xs[r][m]])
# Exact convex-endpoint comparison: both norm ratios are <36 throughout [2/5,33].
endpoints=[]
for eps in (1,-1):
    for t in (Fraction(2,5),Fraction(33)):
        f=t-4+15/t if eps==1 else t+2+12/t
        assert f<36;endpoints.append([eps,str(t),str(f)])
print(json.dumps(dict(synthetic_pairs=n,primitive_reductions=normalized,norm_identities=norm_controls,budget_inequalities=inequalities,checkpoints=samples,ratio_endpoint_controls=endpoints,gaudron_constant_majorant=True,scope='arithmetic controls only, no actual H2 solutions'),sort_keys=True,indent=2))
