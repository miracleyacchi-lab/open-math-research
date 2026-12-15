from fractions import Fraction as F
from itertools import product
from math import prod, lcm, gcd
import random
rng=random.Random(105220261216)
def vp(x,p):
    if x==0:return float('inf')
    k=0
    while x%p==0:x//=p;k+=1
    return k

def centered(b,n,d):
    A=b**n+1
    j=(-d)%n
    eps=1 if ((d+j)//n)%2 else -1
    u=eps*b**j
    assert (1+b**d*u)%A==0 and 2*abs(u)<A
    return j,eps,u

# Exact modular cut lattice, centered-residue ceiling, and negative bounds.
neg=pos=ceil=table=modular=0
for b,c in ((2,5),(5,2)):
    for n in (range(1,24,2) if b==2 else range(4,37,8)):
        A=b**n+1
        for q in (3,5,7,9):
            N=n*q; Q=(b**N+1)//A
            for d in range(N):
                j,eps,u0=centered(b,n,d)
                t=N-d-j
                if t==0:
                    assert eps==1 and u0==b**(N-d)
                    assert all(abs(u0+k*A)>=u0 for k in (-2,-1,0,1,2));ceil+=1
                    continue
                assert t>0 and d<=N-n
                C=(b**(N-d)-u0)//A
                assert C>0 and A*C==b**(N-d)-u0
                assert (N-d-j)%n==0 and ((N-d-j)//n)%2==(eps<0)
                for s in range(1,7):
                    P=1 if s%2 else Q//gcd(Q,b**n+1) # coprime to b,c in these ranges
                    if gcd(P,b*c)>1:P=1
                    M=c**s*P
                    rem=(pow(b,N-d,A*M)-u0)%(A*M)
                    assert rem%A==0 and rem//A==C%M
                    modular+=1
                    for k in (C%M-M,C%M-2*M,C%M,C%M+M):
                        U=u0+k*A;assert (1+b**d*U)%A==0
                        Z=(1+b**d*U)//A
                        assert Q-Z==b**d*(C-k) and (Q-Z)%(b**d*M)==0
                        if U<0:
                            rho=(-C-1)%M+1 if b==5 or eps==1 else (-C)%M
                            assert abs(U)>=A*rho-u0
                            neg+=1
                            if b==5:
                                assert Z%2 and U%4==1 and k<0
                                bound=1 if s==1 else 3
                                if s>=3 and d%2==0:bound=7
                                if s>=4:bound=(15,3,7,11)[d%4]
                                assert abs(U)>=bound*A+1
                                table+=1
                        elif U>0:
                            k0=C%M if eps==1 else (C-1)%M+1
                            assert U>=u0+A*k0
                            if b==5 and s>=2 and eps==1 and k!=0:
                                assert k>=4 and U>=4*A+1
                            pos+=1
# Direct threshold-negative guarantee even at equality d=N-n.
for n in (4,12,20):
    A=5**n+1
    for q in (3,5,7):
        N=n*q; d=N-n
        assert centered(5,n,d)==(0,-1,-1)
        assert all(abs(-1+k*A)>=5**(N-d) for k in (-2,-1,1,2))
        assert -1%4!=1;ceil+=1

# Exact quotient examples, no claim to satisfy H2 or full tree closure.
def factor(n):
    fs=[];k=2
    while k*k<=n:
        while n%k==0:fs.append(k);n//=k
        k+=1 if k==2 else 2
    if n>1:fs.append(n)
    return fs

def divisors(n):return [d for d in range(1,n+1) if n%d==0]
coverage=groups=signs=0
for b,c in [(2,5),(5,2)]:
    for n in (range(1,10,2) if b==2 else [4]):
        for q in (3,5,7,9,11,15):
            N=n*q
            if b**N>10**14:continue
            A=b**n+1;Q=(b**N+1)//A;fs=factor(Q)
            if len(fs)!=len(set(fs)) or gcd(Q,A)!=1:continue
            hs={p:min(d for d in divisors(N) if N//d%2 and pow(b,d,p)==p-1) for p in fs}
            if b==5: assert all(p%8==1 for p in fs)
            assert lcm(n,*hs.values())==N
            groups+=1
            for kappa in range(n,N,2*n):
                z=(b**kappa+1)//A
                untouched=[p for p in fs if z%p==0]
                # Test all subsets that actually divide the small residual quotient.
                for mask in range(1<<len(untouched)):
                    S=[p for i,p in enumerate(untouched) if mask>>i&1]
                    L=lcm(n,*(hs[p] for p in S));m=N-kappa
                    assert L<N and kappa%L==0 and kappa//L%2 and m%L==0 and m//L%2==0
                    C=(b**m-1)//A
                    s=vp(C,c)
                    if b==5:
                        assert s==3+vp(m//L,2)
                        assert 2**max(1,s-3)<=N//L-1
                    elif s:
                        assert (m//L)%4==0 and 5**max(0,s-1-vp(L,5))<=N//L-1
                    coverage+=1
                if b==5:
                    # Every unsigned divisor of z is 1 mod8, even if composite.
                    zf=factor(z)
                    assert all(p%8==1 for p in zf)
                    for mask in range(1<<len(zf)):
                        v=prod(p for i,p in enumerate(zf) if mask>>i&1)
                        assert v%8==1 and (-v)%4==3
                        signs+=1

# Synthetic integer forests, all labels >=7, 1 mod3. Test parity-repaired
# congruences/error envelopes, direct threshold coverage, and integrated sums.
synthetic=thresholds=repairs=0
for _ in range(900):
    n=rng.randrange(1,20)
    pars=[-1]+[rng.randrange(-1,i) for i in range(1,n)]
    children=[[j for j in range(n) if pars[j]==i] for i in range(n)]
    anc=[]
    for i,p in enumerate(pars):anc.append(anc[p]+[p] if p>=0 else [])
    sub=[{j for j in range(n) if j==i or i in anc[j]} for i in range(n)]
    roots=[i for i,p in enumerate(pars) if p==-1]
    h=[];w=[]
    for i in range(n):
        hi=rng.randrange(1,6); wi=rng.randrange(5)
        if (hi+wi)%2==0:wi+=1
        if 2**hi*5**wi<8:hi+=2
        h.append(hi);w.append(wi)
    ms=[2**hi*5**wi for hi,wi in zip(h,w)];D=prod(ms)
    def ev(marks):
        z=[0]*n
        for i in reversed(range(n)):z[i]=marks[i] if i in marks else ms[i]*prod(z[j] for j in children[i])-1
        return z
    ps=ev({}); Q=prod(ps[r] for r in roots)
    assert all(p>=7 and p%3==1 for p in ps)
    assert D==Q*prod(F(p+1,p) for p in ps)
    weights=[prod(ms[j] for j in sub[i]) for i in range(n)]
    Pd=[sum(w[j] for j in anc[i]) for i in range(n)];dd=[Pd[i]+w[i] for i in range(n)]
    hh=[sum(h[j] for j in anc[i])+h[i] for i in range(n)]
    M=max(dd);wstar=max(w[i] for i in roots); sumB=0;sumrt=0; count=[0]*n;rootfree=0
    for t in range(1,M+1):
        S=[i for i in range(n) if Pd[i]<t<=dd[i]]
        assert S and set.union(*(sub[i] for i in S))=={i for i in range(n) if dd[i]>=t}
        assert sum(len(sub[i]) for i in S)==sum(dd[i]>=t for i in range(n))
        for i in S:
            for j in sub[i]:count[j]+=1
        sumrt+=len(S)
        allminus={i:-1 for i in S};G=prod(F(weights[i],2) for i in S)
        rootless=not any(i in roots for i in S)
        assert rootless==(t>wstar);rootfree+=rootless
        if len(S)%2==0:
            i=min(S,key=lambda i:t-Pd[i]);r=t-Pd[i];sumB+=r
            markers=dict(allminus);markers[i]=2*5**r-1
            Gnew=G*F(2,markers[i]);assert Gnew>=4
            repairs+=1
        else:
            markers=allminus;Gnew=G
        z=ev(markers); Z=prod(z[i] for i in roots);P=prod(ps[i] for i in roots if not(sub[i]&set(S)))
        assert Z<0 and Z%2==1
        assert (Q-Z)%(5**t*2**(2 if rootless else 1)*P)==0
        # Envelope is general, not an actual-source equation on synthetic input.
        A=626;assert abs(A*Z-1)<=A*D/Gnew
        thresholds+=1
    assert sumrt==sum(w) and count==dd and 4*sumB<=sum(x*(x+1) for x in w)
    assert rootfree==M-wstar
    synthetic+=1
assert 2**76<=5**33<2**77
assert 9+65+1==75
print('PASS',modular,'exact residual-lattice modulus controls;',ceil,'depth ceilings')
print('PASS',neg,'negative-residue;',pos,'positive-residue;',table,'five negative 2-adic table controls')
print('PASS',groups,'exact squarefree coprime quotient controls;',coverage,'untouched-order coverage;',signs,'shadow divisor sign controls')
print('PASS',synthetic,'synthetic forests;',thresholds,'frontiers;',repairs,'even parity repairs and integrated counting')
print('LIMIT exact small arithmetic and synthetic checks, not actual H2 solution existence, universal X bound, or Lean verification')
