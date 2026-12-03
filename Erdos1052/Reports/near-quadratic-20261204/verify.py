#!/usr/bin/env python3
"""Independent modular checks for the paired-multiplier reduction.
This is not a test of the transcendence theorems or an H2 search.
"""
from math import gcd
from fractions import Fraction
import json

def C5(f,m):
    P=5**(m+1)
    chi=(-1)**((f*f-1)//8)
    x=(pow(2,f,P)+chi*pow(2,(f+1)//2,P)+1)%P
    assert x%5==0
    return x//5

def N(f,P):
    chi=(-1)**((f*f-1)//8)
    return (pow(2,f,P)-chi*pow(2,(f+1)//2,P)+1)%P

def residue_lift(r,mmax):
    step=8;x=r;out={0:r}
    for m in range(1,mmax+1):
        P=5**m
        choices=[x+j*step for j in range(5) if C5(x+j*step,m)==P-1]
        assert len(choices)==1
        x=choices[0];step*=5;out[m]=x
    return out

a=json.load(open('audit.json'));cnt=0;gcnt=0;norm_count=0;ineq=0;checkpoints=[]
for r in (1,3):
    xs=residue_lift(r,100)
    for m in (4,10,20,50,100):checkpoints.append([r,m,xs[m]])
    # The two quadratic polynomials are obtained by eliminating the signed
    # source, independently of the Hensel lift of z used by audit.py.
    for m in range(4,101,2):
        P=5**m
        for j in (0,1,2,7):
            q=xs[m]+8*P*j
            assert q>3 and q%8==r and gcd(q,10)==1
            assert C5(q,m)==P-1
            for eps in (1,-1):
                t=(eps*N(q,P))%P
                xi=((1-t)*pow(2,-1,P))%P
                b,c=(-4,15) if eps==1 else (2,12)
                assert (xi*xi+b*xi+c)%P==0
                # Independently use a CRT with the imposed common divisor.
                for d in (1,7,11):
                    modulus=d*P
                    L=d*((-pow(6*q*d,-1,P))%P)
                    k=d*(((t-1)*pow(12*q*d,-1,P))%P)
                    if L==0:L+=modulus
                    if k==0:k+=modulus
                    assert (6*q*L+1)%P==0
                    J=(6*q*L+1)//P
                    if J%5==0:L+=modulus;J+=6*q*d
                    g=gcd(k,L);K=k//g;V=L//g
                    assert g%5 and V%5 and gcd(K,V)==1
                    assert (12*q*k-(t-1))%P==0
                    assert (K-xi*V)%P==0
                    # Check norm after primitive reduction, not just raw pair.
                    F=K*K+b*K*V+c*V*V
                    assert F>0 and F%P==0
                    assert g*g*F==k*k+b*k*L+c*L*L
                    Mp=(6*q*k+1)*J
                    assert 36*q*q*k*L<Mp*P
                    assert 36*q*q*g*g*K*V<Mp*P
                    cnt+=1;gcnt+=1;norm_count+=1;ineq+=2
assert checkpoints==a['checkpoints']
assert [cnt,gcnt,norm_count,ineq]==[a['synthetic_pairs'],a['primitive_reductions'],a['norm_identities'],a['budget_inequalities']]
# Prove each quadratic F/(kL) is convex on the positive axis by its
# second derivative 2c/t^3>0. Integer endpoint comparisons suffice.
for b,c in ((-4,15),(2,12)):
    assert c>0
    for n,d in ((2,5),(33,1)):
        assert n*n+b*n*d+c*d*d < 36*n*d
print(json.dumps(dict(synthetic_pairs=cnt,primitive_reductions=gcnt,norm_identities=norm_count,budget_inequalities=ineq,checkpoints=checkpoints,endpoint_controls=4,all_shared_controls_match=True),sort_keys=True,indent=2))
