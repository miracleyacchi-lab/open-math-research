from fractions import Fraction as Q
from math import prod
from itertools import product
import random
import sympy as sp

rng=random.Random(1052_1215)
def bp(b,n):return Q(b)**n
def check_norm(b,ell,F,u,N,t,qs,p=None,independent=False,scalar=True):
    k=len(u); g,s=divmod(N,t)
    rho=[u[i]-g*qs[i] for i in range(k)]
    r=[t*u[i]-N*qs[i] for i in range(k)]
    assert r==[t*rho[i]-s*qs[i] for i in range(k)]
    C=sum(map(abs,F.values()))
    coeff=[Q(0)]*t
    for I,c in F.items():
        e=sum(q*x for q,x in zip(qs,I))
        q,j=divmod(e,t)
        coeff[j]+=c*bp(b,sum(a*x for a,x in zip(rho,I)))*(-bp(b,-s))**q
    cols=[]
    for j in range(t):
        v=[Q(0)]*t
        for i,c in enumerate(coeff):
            q,e=divmod(i+j,t)
            v[e]+=c*(-bp(b,-s))**q
        cols.append(v)
    mat=sp.Matrix(t,t,lambda i,j:sp.Rational(cols[j][i].numerator,cols[j][i].denominator))
    det=mat.det()
    J=Q(int(det.p),int(det.q))
    if independent:
        z=sp.Symbol('z')
        P=sum(sp.Rational(c.numerator,c.denominator)*z**i for i,c in enumerate(coeff))
        Z=z**t+sp.Rational(1,b**s)
        assert sp.resultant(Z,P,z)==det
    D=sum(max(-v,0) for v in r)
    I=J*b**D
    assert I.denominator==1 and I
    assert I.numerator%ell
    assert abs(I)<=C**t*b**sum(map(abs,r))
    # Exact scalar protection for the norm, before clearing.
    const=F.get((0,)*k,0)%ell if scalar else sum(c*prod(pow(b,v*x,ell) for v,x in zip(u,I0)) for I0,c in F.items())%ell
    assert const!=0
    assert J.numerator*pow(J.denominator,-1,ell)%ell==pow(const,t,ell)
    if p is not None:
        assert pow(b,N,p)==p-1
        assert sum(c*prod(pow(b,v*x,p) for v,x in zip(u,I0)) for I0,c in F.items())%p==0
        assert I.numerator%p==0
    return any(v<0 for v in r), any(v<0 for v in rho), s!=0

def approx(u,N,L):
    boxes={}
    for j in range(L**len(u)+1):
        z=tuple((L*((j*v)%N))//N for v in u)
        if z in boxes:
            i=boxes[z]; t=j-i
            qs=[(j*v)//N-(i*v)//N for v in u]
            assert 1<=t<=L**len(u)
            assert all(q>=0 for q in qs)
            assert all(L*abs(t*v-N*q)<N for v,q in zip(u,qs))
            return t,qs
        boxes[z]=j
    raise AssertionError

synthetic=negative=negative_rho=nonzero_s=independent=0
for _ in range(300):
    b,ell=rng.choice([(5,2),(2,5)])
    k=rng.randint(1,4); u=[rng.randint(1,24) for _ in range(k)]
    N=rng.randint(1,35); t=rng.randint(1,8); qs=[rng.randint(0,8) for _ in range(k)]
    F={I:ell*rng.randint(-4,4) for I in product((0,1),repeat=k)}
    F[(0,)*k]+=1
    ind=synthetic<60
    a,bb,c=check_norm(b,ell,F,u,N,t,qs,independent=ind)
    synthetic+=1; negative+=a;negative_rho+=bb;nonzero_s+=c;independent+=ind
approxs=0
for _ in range(1500):
    k=rng.randint(1,5); N=rng.randint(1,15000)
    u=[rng.randint(0,30000) for _ in range(k)]
    L=rng.randint(2,5)
    approx(u,N,L); approxs+=1

# Generate actual local prime trees (distinct ordinary primes); no full UPN claim.
def mul(F,G):
    out={}
    for a,c in F.items():
        for b,d in G.items():
            ab=tuple(x+y for x,y in zip(a,b))
            out[ab]=out.get(ab,0)+c*d
    return {a:c for a,c in out.items() if c}
def build_poly(par,hs,ws,b,marks):
    n=len(par); k=len(marks); loc={v:j for j,v in enumerate(marks)}
    zero=(0,)*k; P=[None]*n
    for i in reversed(range(n)):
        coeff=2**hs[i]*5**ws[i]
        if i in loc:
            coeff//=b**(hs[i] if b==2 else ws[i])
            I=tuple(int(j==loc[i]) for j in range(k))
        else:I=zero
        f={I:coeff}
        for j,p in enumerate(par):
            if p==i:f=mul(f,P[j])
        f[zero]=f.get(zero,0)-1
        P[i]=f
    return P[0]

actual={2:0,5:0}; multi={2:0,5:0}; local_checks={2:0,5:0}; dir_norms=0
for _ in range(10000):
    if min(actual.values())>=75:break
    n=rng.randint(1,4)
    par=[-1]+[rng.randrange(i) for i in range(1,n)]
    hs=[rng.randint(1,4) for _ in range(n)]
    ws=[rng.randint(0,2) for _ in range(n)]
    labels=[0]*n
    for i in reversed(range(n)):
        labels[i]=2**hs[i]*5**ws[i]*prod(labels[j] for j in range(n) if par[j]==i)-1
    p=labels[0]
    if p>10**8 or min(labels)<7 or len(set(labels))!=n or not all(sp.isprime(v) for v in labels):continue
    if Q(prod(2**h*5**w for h,w in zip(hs,ws)),p)>=2:continue
    for b,ell in [(5,2),(2,5)]:
        if actual[b]>=75:continue
        order=int(sp.n_order(b,p))
        if order%2:continue
        N=order//2
        if b==5:
            marks=[i for i in range(n) if ws[i]]
            u=[ws[i] for i in marks]
        else:
            marks=[]
            for i in range(n):
                j=i
                while j>=0 and ws[j]==0:j=par[j]
                if j>=0:marks.append(i)
            u=[hs[i] for i in marks]
        k=len(marks)
        if not k:continue
        F=build_poly(par,hs,ws,b,marks)
        assert all(c%ell==0 for I,c in F.items() if any(I))
        assert F[(0,)*k]%ell
        assert sum(c*b**sum(x*v for x,v in zip(I,u)) for I,c in F.items())==p
        C=sum(map(abs,F.values()))
        H=sum(hs); W=sum(ws)
        if b==5:assert C<=3**H and p>5**sum(u)
        else:assert C<=2**(2*(H-sum(u))+k)*5**W and p>2**sum(u)
        actual[b]+=1; multi[b]+=k>=2
        # Arbitrary denominators, including t not coprime to N, plus signed remainders.
        for t in (1,2,3,5):
            qs=[(2*t*v+N)//(2*N) for v in u]
            check_norm(b,ell,F,u,N,t,qs,p=p)
            local_checks[b]+=1
        t,qs=approx(u,N,2)
        if t<=9:
            check_norm(b,ell,F,u,N,t,qs,p=p)
            dir_norms+=1
# Unprotected binary marks, nonzero mod3 at actual input, t a power of3.
b3=0
for _ in range(100):
    k=rng.randint(1,4);u=[rng.randint(1,20) for _ in range(k)]
    N=rng.randrange(1,40,2);t=rng.choice([1,3,9]);qs=[rng.randint(0,8) for _ in range(k)]
    F={I:rng.randint(-7,7) for I in product((0,1),repeat=k)}
    ev=sum(c*prod(pow(2,v*x,3) for v,x in zip(u,I0)) for I0,c in F.items())%3
    if ev==0:F[(0,)*k]+=1
    check_norm(2,3,F,u,N,t,qs,scalar=False)
    b3+=1
print('PASS',b3,'unprotected binary 3-power denominator controls')
print('PASS',synthetic,'source-blind exact norms;',independent,'independent resultant comparisons;',negative,'negative r;',negative_rho,'negative rho;',nonzero_s,'nonzero s')
print('PASS',approxs,'exact simultaneous approximation controls')
print('PASS local actual prime trees (binary,five)',actual[2],actual[5],'; multi-mark',multi[2],multi[5],'; norm divisibilities',local_checks[2],local_checks[5],'; approximate norms',dir_norms)
print('LIMIT not global UPN examples, not absolute X cap or Lean')
