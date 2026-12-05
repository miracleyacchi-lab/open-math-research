"""Independent synthetic coefficient/carry checks, not prime-tree fixtures."""
from fractions import Fraction as F
from math import comb,gcd
from random import Random
import json
import sympy as s
x=s.Symbol('x');rng=Random(20261205)
C={'q1_constructed_integer_polynomials':0,'q1_zero_last_carry':0,'q1_c_gt_1':0,'q1_exact_carry_bounds':0,'q1_sum_identity':0,'q_gt_1_formal_series':0,'q_gt_1_exact_compositions':0,'q_gt_1_norm_checks':0,'binomial_integrality_checks':0}
# Construct from the proposed carries, then check using direct evaluation.
for c in (1,2,5,25):
    for _ in range(200):
        R=int(s.nextprime(rng.randrange(30,5000)))
        if gcd(R,c)!=1:continue
        t=rng.randrange(2,12);m=[1];A=[R]
        for j in range(1,t):
            if c==1:mj=rng.randrange(-5,6) if j<t-1 else 0
            else:mj=(m[-1]*pow(R,-1,c**j))%(c**j)+c**j*rng.randrange(-2,3)
            a=R*mj-m[-1];assert a%c**j==0
            A.append(a);m.append(mj)
        A += [rng.randrange(-3,4)*c**j for j in range(t,t+3)]
        P=s.Poly(sum(a*x**j for j,a in enumerate(A)),x)
        assert int(P.eval(R))%R**t==0
        N=sum((F(abs(a)*2**j,R) for j,a in enumerate(A)),F(0))
        assert all(abs(mj)*2**j<=N for j,mj in enumerate(m));C['q1_exact_carry_bounds']+=t
        C['q1_constructed_integer_polynomials']+=1
        if c>1:
            assert all(gcd(mj,c)==1 for mj in m);assert 2**(t-1)<=N;C['q1_c_gt_1']+=1
        if m[-1]==0:
            C['q1_zero_last_carry']+=1
            lhs=F(P.eval(1),R)-(1-F(1,R))*sum(m)
            rhs=sum((F(a,R) for a in A[t:]),F(0))
            assert lhs==rhs and abs(lhs)<=N*F(1,2**t)
            C['q1_sum_identity']+=1
# Verify the arbitrary-q formula by constructing rational formal series
# and composing by an integer polynomial, using exact symbolic algebra.
for c,q in [(2,3),(2,5),(5,2),(5,3),(25,3)]:
    ell=int(next(iter(s.factorint(c))));assert gcd(c,q)==1
    r=2*q*q;V=((1+c*r)**q-1)//c
    v=(1-(1-c*x)**q).expand()/c
    for _ in range(60):
        R=int(s.nextprime(2*V+rng.randrange(1,10000)));t=rng.randrange(2,7)
        m=[1];A=[s.Integer(R)]
        for j in range(1,t):
            mj=(q*q*m[-1]*pow(R,-1,c**j))%(c**j)+c**j*rng.randrange(-2,3)
            a=R*mj-q*q*m[-1];assert a%c**j==0
            A.append(s.Rational(a,q**(2*j)));m.append(mj)
        G=sum(A[j]*x**j/R for j in range(t));L=sum(s.Rational(m[j],q**(2*j))*x**j for j in range(t))
        h=s.Poly(L.subs(x,v).expand(),x);h0=s.Poly(G.subs(x,v).expand(),x)
        diff=s.Poly((1-v/R)*h.as_expr()-h0.as_expr(),x)
        assert all(diff.nth(j)==0 for j in range(t));C['q_gt_1_exact_compositions']+=1
        for j in range(t):
            z=h.nth(j)*q**(2*j);assert z.q==1 and int(z)%ell!=0
        N=sum((abs(h0.nth(j))*r**j for j in range(t)),s.Integer(0))
        assert abs(h.nth(t-1))*r**(t-1)<=2*N and N>=2**(t-2)
        C['q_gt_1_norm_checks']+=1;C['q_gt_1_formal_series']+=1
for _ in range(3000):
    q=rng.randrange(1,50);k=rng.randrange(0,300);j=rng.randrange(0,31)
    a=s.binomial(s.Rational(k,q),j)*q**(2*j)
    assert a.q==1;C['binomial_integrality_checks']+=1
print(json.dumps(C,indent=2,sort_keys=True))
