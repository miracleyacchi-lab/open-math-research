#!/usr/bin/env python3
"""Independent SymPy rational-polynomial and exact cutoff audit."""
from fractions import Fraction as Q
from math import ceil, prod
import json, random
import sympy as s

x=s.Symbol('x')

def ceilq(x):return -(-x.numerator//x.denominator)
def dyadic_ge(j,delta,base):
    # Test 2**(delta*j) >= base without huge powers of 2.
    z=base**delta.denominator
    return delta.numerator*j >= (z-1).bit_length()
def cap(alpha,theta,C,primitive):
    delta=alpha-theta;B=(C+2).bit_length()+10
    j0=max(1,ceilq(2/delta))
    if primitive:
        eps=min(alpha,1-theta)/2;P=1<<ceilq(1/eps)
        j0=max(j0,ceilq(Q(P+2)/(alpha-eps)),ceilq(Q(P+(C+7).bit_length())/(1-eps-theta)))
        K=4*(C+1)
    else:K=6*(C+1)
    if not dyadic_ge(j0,delta,K*(j0+B)):
        lo=j0;hi=2*j0
        while not dyadic_ge(hi,delta,K*(hi+B)):lo=hi;hi*=2
        while hi-lo>1:
            m=(lo+hi)//2
            if dyadic_ge(m,delta,K*(m+B)):hi=m
            else:lo=m
        j0=hi
    return j0

def main():
    rng=random.Random(12041052); signed=normchecks=0
    # Different implementation: keep exact rational polynomials, clear
    # denominators only after the entire forest has been formed.
    for _ in range(180):
        beta=rng.choice((2,5));gamma=7-beta;H=rng.randint(2,12)
        fs=[];us=[];ps=[];es=[];R=0;G=1;parent=set();length=[]
        for i in range(rng.randint(1,7)):
            avail=[k for k in range(i) if k not in parent]
            cs=rng.sample(avail,rng.randint(0,min(2,len(avail))))
            parent.update(cs);h=rng.randint(0,14);w=rng.randint(0,3)
            if beta==2:h=max(h,2)
            else:w=max(w,2)
            # nearest with ties rounded DOWN instead of UP.
            j=(2*h+H-1)//(2*H);delta=h-j*H;signed+=delta<0
            R+=abs(delta)+3*w
            f=s.Poly(s.Rational(beta)**delta*gamma**w*x**j*prod((fs[k].as_expr() for k in cs),start=1)-1,x)
            p=beta**h*gamma**w*prod(ps[k] for k in cs)-1
            assert f.eval(beta**H)==p
            E=max(0,-delta)+sum(es[k] for k in cs)
            assert all(v.q==1 for v in (f*beta**E).all_coeffs())
            u=beta**max(0,delta)*gamma**w*prod(us[k] for k in cs)+1
            assert sum(abs(v) for v in f.all_coeffs())<=u
            fs.append(f);ps.append(p);es.append(E);us.append(u)
            # choose last child, not first; collect lengths bottom-up.
            if cs:length[cs[-1]]+=1;length.append(length[cs[-1]]);length[cs[-1]]=0
            else:length.append(1)
        roots=[k for k in range(len(fs)) if k not in parent]
        G=prod(l+1 for l in length if l)
        assert sum(length)==len(fs)
        E=sum(es[k] for k in roots)
        P=s.Poly(beta**E*prod((fs[k].as_expr() for k in roots),start=1),x)
        assert P.eval(beta**H)==beta**E*prod(ps[k] for k in roots)
        assert sum(abs(v) for v in P.all_coeffs())<=beta**R*G
        normchecks+=1
    # Verify exact finite cutoffs for rational exponent pairs. The proof
    # of monotonicity is in PROOF.md; these checks are only regressions.
    # Independent exception-approximation budgets, including negative offsets.
    approx=0;exact_divisions=0
    for _ in range(400):
        k=rng.randrange(1,3);Q0=12*(k+1);M=Q0**k
        B=rng.randrange(2*M,8*M+1)
        un=[]
        for i in range(rng.randrange(1,8)):
            j=rng.randrange(0,6);de=rng.randrange(-10,11)
            if j==0:de=abs(de)
            un.append((j,de))
        hs=[rng.randrange(1,5*B) for _ in range(k)];W=rng.randrange(0,8)
        R0=sum(abs(de) for _,de in un)+3*W
        n=sum(j*B+de for j,de in un)+sum(hs)+1
        for q in range(1,M+1):
            js=[(2*q*h+B)//(2*B) for h in hs]
            if all(Q0*abs(q*h-j*B)<B for h,j in zip(hs,js)):break
        else:raise AssertionError('pigeonhole failed')
        H,s0=divmod(B,q);assert H>=2
        R1=sum(abs(de+j*s0) for j,de in un)+sum(abs(h-j*H) for h,j in zip(hs,js))+3*W
        assert q*R1<=M*R0+Q(k*B,Q0)+Q(M*M*(n+1+R0),B)+Q(M*k,Q0)
        if s0==0:
            assert q*R1<=M*R0+Q(k*B,Q0)
            exact_divisions+=1
        approx+=1
    rows=[];endpoints=0
    for alpha,theta in [(Q(2,3),Q(1,3)),(Q(1),Q(1,2)),(Q(3,4),Q(0)),(Q(9,10),Q(4,5))]:
        for C in (0,1,10):
            for primitive in (False,True):
                j=cap(alpha,theta,C,primitive);delta=alpha-theta;B=(C+2).bit_length()+10
                K=(4 if primitive else 6)*(C+1)
                for k in (j,j+1,j+10):
                    assert dyadic_ge(k,delta,K*(k+B))
                    if primitive:
                        eps=min(alpha,1-theta)/2;P=1<<ceilq(1/eps)
                        assert (alpha-eps)*k>=P+2
                        assert (1-eps-theta)*k>=P+(C+7).bit_length()
                    endpoints+=1
                rows.append([str(alpha),str(theta),C,'primitive' if primitive else 'quotient',str(j)])
    print(json.dumps({'symbolic_norm_controls':normchecks,'negative_roundings':signed,'cutoff_endpoint_controls':endpoints,'exception_approximation_controls':approx,'exact_division_controls':exact_divisions,'cutoffs_log2_n':rows},indent=2))
if __name__=='__main__':main()
