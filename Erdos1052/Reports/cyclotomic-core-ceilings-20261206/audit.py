"""Exact finite regressions for the cyclotomic-core ceiling theorem."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, prod
import json
import sympy as sp

count = Counter()
def ceil(x): return -((-x.numerator)//x.denominator)
def subsets(xs):
    for k in range(len(xs)+1): yield from combinations(xs,k)
@lru_cache(None)
def factor(n): return {int(p):int(k) for p,k in sp.factorint(n).items()}
def val(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k
@lru_cache(None)
def norm(beta,m,primes):
    R=prod(primes); d=m*prod(p-1 for p in primes)
    Q=F(1)
    for S in subsets(primes):
        term=beta**(m*prod(S))+1
        Q=Q*term if (len(primes)-len(S))%2==0 else Q/term
    assert Q.denominator==1
    return Q.numerator,d,F(Q,beta**d)

def core(beta,m,primes,T,Ds,rounding=True):
    Q,d,f=norm(beta,m,primes); A,d0,f0=norm(beta,m,T)
    outside=tuple(p for p in primes if p not in T);q=min(outside)
    eps=(-1)**len(outside); g=f/f0**eps;x=F(1,beta**m)
    assert abs(g-1)<2*x**q
    assert abs(f-f0**eps)<4*x**q
    assert (g>1)==(len(primes)%2==1)
    count['core_normalizations']+=1
    if not rounding:return
    lo=1 if eps==-1 else d0+1; hi=min(d,m*q-d0-4)
    for v in range(lo,hi+1):
        target=f0**eps*beta**v
        if eps==-1:
            assert target.denominator==A and abs(f*beta**v-target)<F(1,A)
        else:assert target.denominator==1 and abs(f*beta**v-target)<1
        for D in Ds:
            if gcd(D,beta)!=1:continue
            y=ceil(f*beta**v/D)
            expected=(target//D+1) if eps==1 and g>1 else ceil(target/D)
            assert y==expected
            count['rounding_comparisons']+=1
            count['inverse_roundings' if eps==-1 else 'direct_roundings']+=1

for beta in (2,5):
    for m in (1,2,3):
        for ps in subsets((3,5,7,11)):
            if not ps:continue
            for T in subsets(ps):
                if T!=ps:core(beta,m,ps,T,(1,2,3,5,7,9,11,25))
    for T in ((),(3,),(5,),(3,5)):
        for q in (13,17,23):
            for extra in ((q,),(q,29)):
                ps=tuple(sorted(T+extra));core(beta,1,ps,T,(1,2,3,5,9,11))

# Generalized binary trap: use reduced coprime odd numerator/denominator.
for a in range(1,36,2):
    for E in range(3,102,2):
        if gcd(a,E)!=1:continue
        k=E.bit_length();t0=k+1
        for t in range(t0,t0+k+1):
            rem=(-a*2**t)%E
            if rem%2:break
        else:raise AssertionError('no odd remainder')
        z=ceil(F(a*2**t,E));assert z>=3 and z%2 and z<=9*a*E
        period=int(sp.n_order(2,E*z));assert period<=9*a*E**2
        for j in (1,2,7):
            v=t+j*period; rem2=(-a*pow(2,v,E))%E
            assert rem2==rem and (a*pow(2,v,E*z)+rem2)%(E*z)==0
            assert rem2%2 and v>t
            count['binary_composite_congruences']+=1
        count['generalized_binary_traps']+=1
for a in range(1,100,2):
    z=2*a+1;P=int(sp.n_order(2,z))
    assert P<=z and (a*pow(2,1+P,z)+1)%z==0
    count['unit_positive_traps']+=1

# Five-remainder scaling: count admissible consecutive consumed values.
for E in range(1,81):
    if E%5==0:continue
    for a in range(1,12):
        if gcd(a,E)!=1:continue
        for v in range(2,11):
            ys=[a*5**t//E+1 for t in range(v,-1,-1)]
            rs=[E*y-a*5**t for y,t in zip(ys,range(v,-1,-1))]
            assert all(1<=r<=E for r in rs)
            # A contiguous skipped run has y_j=5 y_(j+1).
            k=1
            while k<len(ys) and ys[k-1]==5*ys[k]:k+=1
            assert 5**(k-1)<=E
            count['five_skipped_runs']+=1
            if ys[0]+1==5*ys[1]:
                k=2
                while k<len(ys) and ys[k-1]==5*ys[k]:k+=1
                assert 5**(k-1)<=2*E
                count['five_start_runs']+=1

# Exceptional direct core A=5, D=5. Test the rational inequalities and
# modulus-11 forced factors, not primality of entire constructed paths.
for q0 in list(sp.primerange(7,250)):
    q=int(q0);u=F(1,4**q)
    assert (u+u/15)/(1-u/15)<F(9,8)*u
    assert F(2)-F(1,1024)<2-2*u
    assert F(5,4)-F(1,8192)<F(5,4)*(1-u)
    p=2*4**q-1
    assert any((1+pow(2,j,11)*(p-1))%11==0 for j in range(1,11))
    p=5*4**(q-1)-1; p1=8*p-1
    assert p%3==1 and any((1+pow(2,j,11)*(p1-1))%11==0 for j in range(1,11))
    assert F(3,2)/(p-F(1,2))>F(9,8)*u
    assert F(5,8)/u<F(8,9)/u and F(5,2)/u>2/u+2
    count['special_D5_prime_indices']+=1

@lru_cache(None)
def tree(p):
    par={};ch={}
    def walk(v,pa):
        if v in par:raise ValueError('repeat')
        ff=factor(v+1);cs=tuple(q for q in ff if q not in (2,5))
        if any(ff[q]!=1 for q in cs):raise ValueError('repeated child')
        par[v]=pa;ch[v]=cs
        for q in cs:walk(q,v)
    walk(p,None);return par,ch

def forest(Q):
    roots=[];par={};ch={}
    for p,k in factor(Q).items():
        if p in (2,5):continue
        if k!=1:raise ValueError('repeated root')
        pp,cc=tree(p)
        if set(par)&set(pp):raise ValueError('overlap')
        roots.append(p);par.update(pp);ch.update(cc)
    f=prod((F(p+1,p) for p in par),start=F(1))
    if f>=2:raise ValueError('abundance')
    return roots,par,ch

def paths(p,ch):
    if not ch[p]:yield (p,)
    else:
        for q in ch[p]:
            for P in paths(q,ch):yield (p,)+P

def check_packet(beta,m,ps,host):
    gamma=7-beta;Q,d,f=norm(beta,m,ps);roots,par,ch=forest(Q)
    assert set(par)<=set(host[1])
    H=sum(val(p+1,beta) for p in par);W=val(Q,gamma)+sum(val(p+1,gamma) for p in par)
    budget=beta**H*gamma**W
    assert F(budget,Q)==prod((F(p+1,p) for p in par),start=F(1))
    if not roots:count['empty_packets']+=1;return
    for P in (P for root in roots for P in paths(root,ch)):
        C=Q//P[0];Di=C;Hi=0;records=[]
        for i,p in enumerate(P):
            b=val(p+1,beta);nextp=P[i+1] if i+1<len(P) else 1
            J=(p+1)//nextp;assert J*nextp==p+1
            records.append((p,b,Di,Hi));Di*=J//beta**b;Hi+=b
        D=Di;ell=D.bit_length();HP=Hi
        assert D*beta**HP==Q*prod((F(p+1,p) for p in P),start=F(1))
        assert D<=beta**(H-HP)*gamma**W
        count['actual_local_paths']+=1
        for T in subsets(ps):
            if T==ps:continue
            A,d0,f0=norm(beta,m,T);q=min(set(ps)-set(T));eps=(-1)**(len(ps)-len(T))
            if beta==2:
                assert m*q<=2*d0+2*ell+10+11*A*A*D*D
                if eps==1:assert m*q<=2*d0+2*ell+10+11*A*D*D
            else:assert 4*m*q<=8*d0+24+4*(d0+3)*ell+ell**2
            count['actual_local_core_bounds']+=1
            if beta==2 and m==2 and not T and eps==1 and D==5:assert q<=5
            B=d0+2*ell+6 if beta==2 else d0+ell+1
            for p,b,D0,H0 in records:
                for j in range(b):
                    v=d-H0-j
                    if not B<v<=m*q-d0-4:continue
                    y=p if j==0 else (p+1)//beta**j
                    target=f0**eps*beta**v
                    expected=target//D0+1 if eps==1 and f>f0 else ceil(target/D0)
                    assert y==expected
                    count['actual_high_indices']+=1

for beta in (2,5):
    for n in range(1,27):
        try:host=forest(beta**n+1)
        except ValueError:continue
        if beta==2 and val(2**n+1,5)>2:continue
        count['admitted_local_sources']+=1
        for m in range(1,n+1):
            for ps in subsets(tuple(p for p in factor(n) if p!=2)):
                if not ps or n%(m*prod(ps)) or (n//(m*prod(ps)))%2==0:continue
                check_packet(beta,m,ps,host)
                count['actual_local_packets']+=1
for a,e in ((2,1),(6,1),(18,4)):
    P=set()
    for beta,n in ((2,a),(5,e)):
        R,par,ch=forest(beta**n+1);assert not P.intersection(par);P.update(par)
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    count['known_exact_E_controls']+=1
count['actual_high_indices']+=0
print(json.dumps({'status':'PASS','scope':'Exact finite rational and modular regressions, locally admitted source forests and three known E controls outside H2. Not a universal proof or actual H2 solution.','counts':dict(sorted(count.items()))},indent=2))
