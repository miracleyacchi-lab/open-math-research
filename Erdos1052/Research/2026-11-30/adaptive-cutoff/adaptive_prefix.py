"""Adaptive exact prefix bound, no assumption on the size of remaining primes."""
from fractions import Fraction as F
from math import prod,gcd,isqrt
from modular_tail_bound import P0,primes_to
import json

def audit(chosen):
    S=P0|set(chosen); B=prod(F(p+1,p) for p in S); assert B<2
    L=B/(2-B); N=L.numerator//L.denominator; assert N>5_000_000
    front=sorted(S-{3}-{q for p in S for q in S if (p+1)%q==0})
    # q|p+1 for p>N. If p <= M, every other ordinary child <= N.
    M=min(100_000_000_000,2*min(front)*N-2)
    ps=primes_to(isqrt(M)); qs=[p for p in ps if p<=10000]
    def prime(n):return n>=2 and all(n%p for p in ps if p*p<=n)
    def path(p):
        d=next((r for r in qs if (2*p-1)%r==0 and 2*p-1>r),None)
        s=(8 if d else 2)*p-1
        return F(p+1,p)*F(s+1,s-1)
    t={q:F(M+2,M) for q in front}; maxima={q:None for q in front}; tested=0; valid=0
    smooth=[];v=0
    while 2*5**v<=M+1:
        u=1
        while 2**u*5**v<=M+1:
            if (u+v)%2:smooth.append(2**u*5**v)
            u+=1
        v+=1
    smooth.sort()
    def subset(i,d,first):
        nonlocal tested,valid
        for m in smooth:
            p=m*d-1
            if p>M:break
            if p<=N:continue
            tested+=1
            if path_upper(p)<=t[first]:continue
            if not prime(p):continue
            valid+=1;val=path(p)
            if val>t[first]:t[first]=val;maxima[first]=p
        for j in range(i,len(front)):
            q=front[j]
            if 2*d*q>M+1:break
            subset(j+1,d*q,first)
    def path_upper(p):return F(p+1,p-1)
    for i,q in enumerate(front):subset(i+1,q,q)
    T=F(0);scale=10**40
    def up(x):return F(-(-x.numerator*scale//x.denominator),scale)
    U=96;V=48;surv=0
    for v in range(V+1):
        for u in range(1,U+1):
            m=2**u*5**v;p=m-1
            if p<=N or (u+v)%2!=1:continue
            if (v>0 and gcd(u,v)>1) or (v==0 and not prime(u)):continue
            if any(p%q==0 for q in qs):continue
            T+=up(path(p)-1);surv+=1
    T+=up(F(2*(N+2),N)*(F(5,4*2**U)+F(1,4*5**V)))
    a=sum((p+1 & -(p+1)).bit_length()-1 for p in S);a+=(2-a)%4
    ub=B*prod(t.values())/(1-T)*(1+F(1,2**a))*(1+F(1,5**41))
    return dict(prefix=sorted(S),cutoff=N,M=M,frontier=front,tested=tested,improving_primes=valid,maxima=maxima,tail_survivors=surv,tail=str(T),tail_approx=float(T),upper=str(ub),upper_approx=float(ub),gap=float(2-ub),excluded=ub<2)
if __name__=='__main__':
    j=json.load(open('global_jump_result.json'));print(json.dumps(audit(j['chosen']),indent=2))
