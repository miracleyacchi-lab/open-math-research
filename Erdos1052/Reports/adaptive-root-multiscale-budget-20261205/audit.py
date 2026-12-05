"""Exact arithmetic regression for adaptive root budgets. No proof by testing."""
from fractions import Fraction as F
from itertools import product
from math import prod
import json, random
import sympy as sp

Z=sp.Symbol('Z')

def iroot(n,k):
    lo,hi=0,1
    while hi**k<=n: hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if m**k<=n:lo=m
        else:hi=m
    return lo

def optimal(n,m,B,k):
    if m==0:return 1
    return max(1,iroot(n*m//B,k+1))

def check_opt(n,m,B,k):
    Q=optimal(n,m,B,k)
    if n*m<B:
        assert Q==1 and n*m+B<2*B
    else:
        assert B*Q**(k+1)<=n*m<B*(Q+1)**(k+1)
        assert (n*m+B*Q**(k+1))**(k+1)<=3**(k+1)*B*(n*m)**k*Q**(k+1)
    return Q

def approx(ws,n,Q):
    vals=sorted(set(w for w in ws if w));seen={}
    for s in range(Q**len(vals)+1):
        key=tuple(Q*((s*w)%n)//n for w in vals)
        if key in seen:
            q=s-seen[key];js={w:(q*w+n//2)//n for w in vals}
            assert 1<=q<=Q**len(vals)
            assert all(Q*abs(q*w-n*j)<n for w,j in js.items())
            return q,js
        seen[key]=s
    raise AssertionError('pigeonhole')

def closure(A):
    f=sp.factorint(A)
    if any(p!=2 and j!=1 for p,j in f.items()) or 5 in f:return None
    seen=set();Fs=F(1)
    def tr(p):
        nonlocal Fs
        if p in seen:raise ValueError
        seen.add(p);Fs*=F(p+1,p)
        ff=sp.factorint(p+1)
        if any(q not in (2,5) and j!=1 for q,j in ff.items()):raise ValueError
        return (p,int(ff.get(2,0)),int(ff.get(5,0)),[tr(int(q)) for q in sorted(ff) if q not in (2,5)])
    try:trees=[tr(int(p)) for p in sorted(f) if p not in (2,5)]
    except ValueError:return None
    if not trees or Fs>=2:return None
    return trees, int(f.get(2,0)),Fs

def flatten(t):
    yield t
    for x in t[3]:yield from flatten(x)

def poly(t,jmap):
    p,h,w,ch=t;J=jmap.get(w,0);P=sp.Poly(2**h*5**w,Z,domain=sp.ZZ)
    for t2 in ch:
        P2,J2=poly(t2,jmap);P*=P2;J+=J2
    return P-sp.Poly(Z**J,Z,domain=sp.ZZ),J

def verify_root(t,n,chosen):
    rows=list(flatten(t));p=t[0];H=sum(x[1] for x in rows);N=len(rows)
    ws=[x[2] for x in rows if x[2] in chosen and x[2]>0];M=len(ws);k=len(set(ws));A=sum(x[2] for x in rows if x[2] not in chosen);B=A+H
    Q=check_opt(n,M,B,k);q,js=approx(ws,n,Q) if M else (1,{})
    assert (5**n+1)%p==0
    P,J=poly(t,js);assert P.eval(1)==p and sp.Poly(P.as_expr()-Z**J,Z,modulus=2).is_zero
    # Calculate exact resultant as determinant of multiplication modulo Z^q+5^n.
    # Small finite tests only; proof handles arbitrary q.
    matrix=[[0]*q for _ in range(q)]
    for (d,),v in P.terms():
        for s in range(q):
            a,b=divmod(d+s,q);matrix[b][s]+=int(v)*(-5**n)**a
    det=int(sp.Matrix(matrix).det(method='bareiss'))
    assert det!=0 and det%2 and det%p==0
    err=sum(abs(q*x[2]-n*js.get(x[2],0)) for x in rows)
    assert p<=5**err*2**(q*(H+N))
    assert p**Q<5**(n*M+B*Q**(k+1))
    return H,k,q

rng=random.Random(1052)
counts={'optimal_controls':0,'threshold_profiles':0,'local_threshold_checks':0,'formal_divisor_products':0,'group_products':0,'group_partitions':0,'local_group_inputs':0,'local_groups_admitted':0,'actual_root_markings':0,'actual_root_determinants':0}
for _ in range(20000):
    n=rng.randrange(1,10**10);B=rng.randrange(1,1000);M=rng.randrange(0,1000);k=rng.randrange(1,min(M,24)+1) if M else 0
    check_opt(n,M,B,k);counts['optimal_controls']+=1
for _ in range(10000):
    n=rng.randrange(1,10**7);T=rng.randrange(1,n+1);C=rng.randrange(1,200);M=rng.randrange(0,C+1);B=rng.randrange(1,T*C+1)
    k=rng.randrange(1,min(M,20)+1) if M else 0
    Q=check_opt(n,M,B,k)
    assert (n*M+B*Q**(k+1))**(k+1)<=3**(k+1)*C**(k+1)*T*n**k*Q**(k+1)
    counts['threshold_profiles']+=1
# Exact formal multiplicative sum, with each q^alpha treated as an independent rational variable.
for _ in range(2000):
    primes=rng.sample([3,5,7,11,13,17,19],rng.randrange(0,5));js=[rng.randrange(1,6) for q in primes];zs=[F(rng.randrange(2,100),rng.randrange(1,20)) for q in primes]
    total=F(0)
    for es in product(*(range(j+1) for j in js)):
        total+=prod((F(q-1,q)*z**i if i else F(1)) for q,z,i in zip(primes,zs,es))
    rhs=prod(1+F(q-1,q)*sum((z**i for i in range(1,j+1)),F(0)) for q,z,j in zip(primes,zs,js))
    assert total==rhs
    norm=prod(z**j for z,j in zip(zs,js));assert total/norm==prod(z**(-j)+F(q-1,q)*sum((z**(-i) for i in range(j)),F(0)) for q,z,j in zip(primes,zs,js))
    counts['formal_divisor_products']+=1
# General tensor cut identity, exact polynomial factors at 5.
from functools import lru_cache
@lru_cache(None)
def cyc(b,d):return int(sp.cyclotomic_poly(2*d,Z).subs(Z,5**b))
seen_groups=set()
for u in range(1,50,2):
    f={int(q):int(j) for q,j in sp.factorint(u).items()};qs=list(f)
    for cuts in product(*(range(f[q]+1) for q in qs)):
        axes=[[(tuple(range(c+1)),q**c,1)]+[((i,),q**(i-1),q) for i in range(c+1,f[q]+1)] for q,c in zip(qs,cuts)]
        cells=list(product(*axes));members=[]
        for cell in cells:
            dlist=[prod(q**i for q,i in zip(qs,exps)) for exps in product(*(x[0] for x in cell))]
            members.extend(dlist);m=prod(x[1] for x in cell);R=prod(x[2] for x in cell)
            for b in (1,2):
                assert prod(cyc(b,d) for d in dlist)==cyc(b*m,R)
                counts['group_products']+=1
                if b*m*R<=15:seen_groups.add((b*m,R))
        assert sorted(members)==[int(d) for d in sp.divisors(u)]
        counts['group_partitions']+=1
# Local exact grouped forests (not claimed to come from a full E).
fixtures=[]
for m,R in sorted(seen_groups):
    counts['local_group_inputs']+=1;A=cyc(m,R);f=closure(A)
    if f is None:continue
    trees,v2,Fs=f;counts['local_groups_admitted']+=1;n=m*R;D=m*int(sp.totient(R));H=sum(x[1] for t in trees for x in flatten(t));W=sum(x[2] for t in trees for x in flatten(t));c=H+v2
    assert A*Fs==2**c*5**W
    assert 4*A>=3*5**D and 5**(D-1)<prod(t[0] for t in trees)
    k=max(len({x[2] for x in flatten(t) if x[2]>0}) for t in trees)
    assert (6*c*R)**(k+1)>n*int(sp.totient(R))**(k+1)
    for T in range(1,n+1):
        kT=max(len({x[2] for x in flatten(t) if x[2]>=T}) for t in trees)
        assert ((3*H+1)*R)**(kT+1)*T>n*int(sp.totient(R))**(kT+1)
        assert (4*c*R)**(kT+1)*T>n*int(sp.totient(R))**(kT+1)
        counts['local_threshold_checks']+=1
    fixtures.append({'m':m,'R':R,'n':n,'c':c,'k':k,'roots':[t[0] for t in trees]})
    for t in trees:
        vs=sorted({x[2] for x in flatten(t) if x[2]>0})
        for sel in [set(vs),set(),set(vs[-1:])]:
            verify_root(t,n,sel);counts['actual_root_markings']+=1;counts['actual_root_determinants']+=1
print(json.dumps({'counts':counts,'fixtures':fixtures},sort_keys=True,indent=2))
