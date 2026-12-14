"""Exact checks of the exponent-staircase proof. Python >= 3.9; no packages.
The last test is a synthetic prefix recurrence, NOT a unitary perfect number.
"""
from fractions import Fraction as F
from math import prod, gcd
from collections import Counter

records=Counter()
cases=[
    [(2,1),(3,1)],
    [(2,2),(3,1),(5,1)],
    [(2,1),(3,2),(5,1)],
    [(2,6),(3,1),(5,1),(7,1),(13,1)],
    [(2,18),(3,1),(5,4),(7,1),(11,1),(13,1),(19,1),(37,1),(79,1),(109,1),(157,1),(313,1)],
]

def vp(z,p):
    t=0
    while z%p==0:
        z//=p; t+=1
    return t

def check(c):
    xs=sorted((p**f,p,f) for p,f in c)
    k=len(xs)
    x,p,f=zip(*xs)
    P=[1]; A=[1]
    for v in x:
        P.append(P[-1]*v); A.append(A[-1]*(v+1))
    E=[2*t-a for t,a in zip(P,A)]
    assert E[-1]==0 and min(E[:-1])>0
    for i in range(k):
        assert E[i+1]==x[i]*E[i]-A[i]
        assert E[i]%gcd(2*P[i],A[i])==0
        assert (E[i]+E[i+1])%gcd(A[i],x[i]+1)==0
        assert F(1,x[i]+1)<=F(E[i],2*P[i])<=sum(F(1,y+1) for y in x[i:])
        records['prefix']+=1
    # Test the grouping in the proof from EVERY starting index.
    for j in range(k):
        m=next(m for m in range(1,k-j+1)
               if (x[j+m-1]+1)*E[j] <= 2**(m+1)*P[j])
        assert (512*P[j+m])*E[j]**m * 2**(8*m) <= (512*P[j])**(m+1)*2**(m*m)
        records['groups']+=1
    # Maximum-incidence matching, also outside the singleton-run requirement.
    for j in range(k):
        for e in range(j+1,k):
            b=e-j+1
            chosen={}
            for q in p[e:]:
                w=max(range(j,e),key=lambda i:vp(x[i]+1,q))
                if (x[w]+1)%q==0: chosen[q]=w
            for i in range(j,e):
                if i in chosen.values(): continue
                early=prod(q**vp(x[i]+1,q) for q in p[:e])
                assert E[e]%early==0
                assert x[i]+1 <= E[e]*prod(E[w]+E[w+1] for w in range(i,e))
                assert 2*P[j]<=2**(b-1)*prod(z*z for z in E[j:e+1])
                records['unmatched']+=1
            if all((x[i]+1)*E[i]<=4*P[i] for i in range(j,e+1)):
                if (512*P[e+1])**2 > (512*P[j])**(2**(b+1)-1):
                    for i in range(j,e):
                        assert any(w==i and f[p.index(q)]>=2**(e-i)
                                   for q,w in chosen.items())
            records['windows']+=1
    desc=sorted(f,reverse=True)
    D=max(d for d in range(k+1) if all(desc[i]>=2**(d-i) for i in range(d)))
    for M in range(1,max(f)+2):
        assert D<=sum(t>M for t in f)+M.bit_length()-1
    for b in range(D+2,k+4):
        Q=1-F(1,2**(b+1))
        # Bit length is a strict upper bound for the logarithm.
        assert (2*P[k]).bit_length()+8 <=9*2**k*Q**(k//b)
        records['bounds']+=1
    records['known']+=1

for c in cases: check(c)
for m in range(2,101):
    assert F(m+1)+max(0,F(m*m-8*m,9)) <= F(7,4)**m
    for b in range(2,21):
        for r in range(b):
            assert r+m<=b*m
            assert F(7,8)**m<=(1-F(1,2**(b+1)))**m
            records['aggregation']+=1

# Test nonvacuous fast examples solely for the raw defect recurrence:
# E=1, x=2P, A=2P-1, hence x_i = 2^(S0*2^i).
# All x_i share the base 2; these are NOT purported UPN prefixes.
for b in range(2,7):
    S0=16*2**b+1
    P=2**(S0-1); A=2*P-1
    X=[]
    for i in range(b):
        z=2*P; X.append(z)
        assert (z+1)*(2*P-A)<=4*P
        P*=z; A*=z+1
        assert 2*P-A==1
    assert 2*(S0*2**b+8)>(2**(b+1)-1)*(S0+8)
    for i,q in enumerate([3,5,17,257,65537][:b-1]):
        assert (X[i]+1)%q==0
        assert all((X[w]+1)%q for w in range(b-1) if w!=i)
        assert q**(2**(b-1-i)-1)<X[-1]
        records['synthetic_label']+=1
    records['synthetic_fast']+=1
print(dict(sorted(records.items())))

