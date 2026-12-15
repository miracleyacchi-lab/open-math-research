from fractions import Fraction
from itertools import product
from math import prod
import random
rng=random.Random(105220261215)
def vp(x,p):
    assert x
    v=0
    while x%p==0: v+=1; x//=p
    return v

def rep(b,n,d):
    A=b**n+1
    r=(-pow(b,-d,A))%A
    return r if 2*r<A else r-A

# Exact residue classes and all signed-power cases in broad quotient ranges.
residues=small=negative=0
for b,c in [(2,5),(5,2)]:
    ns=range(1,80,2) if b==2 else range(4,100,8)
    for n in ns:
        A=b**n+1; T=A-b**(n-1)
        assert Fraction(A,T)<(2 if b==2 else Fraction(5,4))
        for d in range(0,4*n+1):
            r=rep(b,n,d)
            j=vp(r,b)
            assert j<n and abs(r)==b**j and abs(r)<T
            for k in range(-4,5):
                u=r+k*A
                assert (1+b**d*u)%A==0
                if k: assert abs(u)>=T
                residues+=1
            # nearest NEGATIVE representative after excluding ALL small residues.
            u=(-r)%A
            if u<T: u+=A
            assert u>=T and (1-b**d*u)%A==0
            negative+=1
            for q in (3,5,7,9):
                N=q*n
                m=N-d-j
                if m<=0: continue
                eps=1 if r>0 else -1
                assert (d+j)%n==0 and ((d+j)//n)%2==(eps==1)
                assert m%n==0 and (m//n)%2==(eps==-1)
                v=vp(b**m-eps,c)
                assert v==vp(b**(N-d)-r,c)
                if b==5:
                    assert v==(1 if eps==-1 else 2+vp(m,2))
                else:
                    if eps==-1: assert v==0
                    elif v: assert m%4==0 and v==1+vp(m,5)
                small+=1
# Exhaustive small n direct bounded interval checker, independent from inverse rep.
exhaustive=0
for b,n in [(2,1),(2,3),(2,5),(5,4)]:
    A=b**n+1; T=A-b**(n-1)
    for d in range(2*n):
        allowed=[u for u in range(-T+1,T) if (1+b**d*u)%A==0]
        assert allowed==[rep(b,n,d)]
        exhaustive+=1

# Synthetic arbitrary marked forests: test BOTH valuations, exact sign and envelope.
# These controls are not asserted to satisfy source identity or primality.
def L(t): return 1-t if t<=0 else t
synthetic=0
for it in range(1200):
    k=rng.randint(1,16)
    parents=[-1]+[rng.randrange(-1,i) for i in range(1,k)]
    cs=[[j for j,p in enumerate(parents) if p==i] for i in range(k)]
    anc=[]
    for i,p in enumerate(parents): anc.append(anc[p]+[p] if p>=0 else [])
    sub=[{j for j in range(k) if j==i or i in anc[j]} for i in range(k)]
    roots=[i for i,p in enumerate(parents) if p==-1]
    # h+w odd guarantees mod-3-clean synthetic labels.
    hw=[]
    for i in range(k):
        h=rng.randint(1,6); w=rng.randint(0,5)
        if (h+w)%2==0:w+=1
        if 2**h*5**w<8: h+=2
        hw.append((h,w))
    ms=[2**h*5**w for h,w in hw]
    def evaluate(marks):
        v=[0]*k
        for i in reversed(range(k)):
            v[i]=marks[i] if i in marks else ms[i]*prod(v[j] for j in cs[i])-1
        return v
    p=evaluate({}); assert all(x>=7 and x%3==1 for x in p)
    D=prod(ms); Q=prod(p[i] for i in roots)
    assert Fraction(D,Q)==prod(Fraction(x+1,x) for x in p)
    for _ in range(3):
        S=[]
        for i in rng.sample(range(k),k):
            if rng.randrange(2) and all(i not in sub[j] and j not in sub[i] for j in S):S.append(i)
        if not S:S=[rng.randrange(k)]
        marks={i:rng.choice((-1,1)) for i in S}
        z=evaluate(marks); Z=prod(z[i] for i in roots)
        assert Z and (Z<0)==(sum(t==-1 for t in marks.values())%2==1)
        G=prod(prod(ms[j] for j in sub[i])//L(t) for i,t in marks.items())
        ds=[]
        for b in (2,5):
            d=min(vp(p[i]-t,b)+sum(vp(ms[j],b) for j in anc[i]) for i,t in marks.items())
            ds.append(d)
        assert (Q-Z)%(2**ds[0]*5**ds[1])==0
        for A in (3,626,5**12+1):
            assert 0<abs(A*Z-1)<=A*D//G
            assert (A*Z-1<0)==(Z<0)
        if len(S)==1 and marks[S[0]]==-1 and S[0] in roots:
            assert Z%3==2
        synthetic+=1

# Genuine tiny exact binary quotient controls, exact trial division.
def factor(n):
    fs=[];i=2
    while i*i<=n:
        while n%i==0:fs.append(i);n//=i
        i+=1 if i==2 else 2
    if n>1:fs.append(n)
    return fs
actual=actual_cuts=actual_qualifying=assigned_actual=0
# Include small source quotients with distinct ordinary closures; no
# primality claim for any source integer above this exact division range.
for b in (2,5):
    for n in range(1,12):
        for q in (3,5,7,11,13):
            N=n*q
            if b**N>10**12:continue
            A=b**n+1; Q=(b**N+1)//A
            pars=[];ms=[];ps=[];seen=set()
            def add(p,par):
                if p in seen or p<7 or p==5:raise ValueError
                seen.add(p); i=len(ps);ps.append(p);pars.append(par)
                fs=factor(p+1);ms.append(prod(x for x in fs if x in (2,5)))
                for x in fs:
                    if x not in (2,5):add(x,i)
            try:
                for p in factor(Q):add(p,-1)
            except ValueError:continue
            D=prod(ms)
            if D>=2*Q:continue
            actual+=1
            assigned=(all(p%3==1 for p in ps) and ((b==2 and n%2==1) or (b==5 and n%8==4)))
            assigned_actual+=assigned
            rs=[i for i,p in enumerate(pars) if p==-1]
            anc=[]
            for i,p in enumerate(pars):anc.append(anc[p]+[p] if p>=0 else [])
            sub=[{j for j in range(len(ps)) if j==i or i in anc[j]} for i in range(len(ps))]
            for i in range(len(ps)):
                for t in (-1,1):
                    z=[0]*len(ps)
                    for j in reversed(range(len(ps))):z[j]=t if i==j else ms[j]*prod(z[l] for l,p in enumerate(pars) if p==j)-1
                    Z=prod(z[j] for j in rs); c=5 if b==2 else 2
                    d=vp(ps[i]-t,b)+sum(vp(ms[j],b) for j in anc[i]); s=vp(ps[i]-t,c)+sum(vp(ms[j],c) for j in anc[i])
                    assert d<N and (A*Z-1)%b**d==0
                    U=(A*Z-1)//b**d; G=prod(ms[j] for j in sub[i])//L(t)
                    assert 0<abs(U)*b**d*G<=A*D and abs(U)<b**(N-d)
                    assert (1+b**d*U)%A==0 and (b**(N-d)-U)%c**s==0
                    if assigned and t==-1 and (b==5 or s>=1):
                        assert abs(U)>=A-b**(n-1)
                        assert (b**d)*prod(ms[j] for j in sub[i])<Fraction(5,2)*D if b==5 else (b**d)*prod(ms[j] for j in sub[i])<4*D
                        actual_qualifying+=1
                    actual_cuts+=1

# Exact constants/shape exclusion bounds, not numerical verification of Yu itself.
assert 19*35**6*5*6*4<10**13
assert 2**76<=5**33<2**77
assert 2**61>77**9 and Fraction(78,77)**9<2
for K in range(7):
    assert 2**(76-K-9)>77**(K+3) and Fraction(78,77)**(K+3)<2
print('PASS',residues,'residue spacing controls;',negative,'negative residues;',exhaustive,'exhaustive small modular intervals')
print('PASS',small,'signed-power exponent parity and exact LTE controls')
print('PASS',synthetic,'synthetic signed antichains, simultaneous congruence, sign, envelope and root mod-3 controls')
print('PASS',actual,'tiny exact quotient forests (arbitrary n, not necessarily 3-clean);',actual_cuts,'singleton cuts')
print('LIMIT',assigned_actual,'of these meet assigned parity and 3-clean conditions;',actual_qualifying,'assigned qualifying cuts')
print('PASS explicit coefficient and K<=6 integer inequalities')
print('LIMIT synthetic/finite controls only; no actual H2 existence, no unrestricted absolute X cap, no Lean or Yu verification')
