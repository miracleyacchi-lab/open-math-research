from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod, gcd
from random import Random
import json
import sympy as sp

rng=Random(105220261208)
counts=Counter()

def val(n,p):
    assert n!=0
    k=0
    while n%p==0:
        n//=p;k+=1
    return k

def word(hs):
    A,B=1,0
    for h in hs:
        M=2**h
        A,B=M*A,M*B+1
    return A,B

def literal(p,hs,k):
    seq=[]
    for _ in range(k):
        for h in hs:
            p=2**h*p-1;seq.append(p)
    return seq

def check_word(p,hs,k):
    A,B=word(hs);V=A**k;D=(A-1)*p-B
    seq=literal(p,hs,k)
    assert D>0 and B<=A-1
    assert seq[-1]*(A-1)==V*D+B
    f=prod(Fraction(q+1,q) for q in seq)
    assert f==Fraction(V*p,seq[-1])
    # Since p is not divisible by 5, the limiting factor's 5-valuation is -nu.
    if p%5:
        lim=Fraction(p*(A-1),D)
        nu=val(D,5)-val(A-1,5)
        assert val(lim.numerator,5)-val(lim.denominator,5)==-nu
        if sum(hs)%4 and (A*p-B-p)%5==0:
            assert nu>=1
            counts['good_mod5_controls']+=1
    counts['word_telescope_controls']+=1

# Odd pure constant run: a genuine sequence of >=3 labels requires stable start residue.
for h in range(1,40,2):
    for p in range(1,5):
        x=p; ok=True
        for j in range(3):
            x=(pow(2,h,5)*x-1)%5
            if x==0:ok=False;break
        if ok:
            assert p==(1 if h%4==1 else 3)
            assert (pow(2,h,5)*p-1-p)%5==0
            counts['constant_run_admissible_residue_cases']+=1
        counts['constant_run_residue_cases']+=1

for _ in range(1200):
    p=rng.randrange(3,250,2)
    if p%5==0:p+=2
    hs=[rng.randrange(1,12) for _ in range(rng.randrange(1,8))]
    k=rng.randrange(1,7)
    check_word(p,hs,k)
    # Let one or more word heights tend to infinity; the exact limit is the fixed initial prefix.
    varying={i for i in range(len(hs)) if rng.randrange(2)} or {rng.randrange(len(hs))}
    j=min(varying)
    prefix=literal(p,hs[:j],1) if j else []
    pref=prod(Fraction(q+1,q) for q in prefix)
    S=sum((Fraction(1,2**sum(hs[:i+1])) for i in range(j)),Fraction())
    assert pref==Fraction(p,1)/(p-S)
    big=[h+(80 if i in varying else 0) for i,h in enumerate(hs)]
    A,B=word(big);theta=Fraction(B,A-1);V=A**k
    appr=Fraction(p,1)/(p-theta+theta/V)
    assert abs(appr-pref)<Fraction(1,2**70)
    counts['growing_word_prefix_limit_controls']+=1

# Any genuine repeated affine word has fewer than p copies (mod start prime p).
for p in list(sp.primerange(3,150)):
    if p==5:continue
    for _ in range(16):
        hs=[rng.randrange(1,12) for _ in range(rng.randrange(1,7))]
        A,B=word(hs);r=0
        for k in range(1,p+1):
            r=(A*r-B)%p
            if r==0:break
        assert r==0 and k<=p
        counts['modular_return_controls']+=1

# Sparse multiaffine polynomials; bitmask for monomial support.
def add(*polys):
    s=defaultdict(int)
    for f in polys:
        for m,c in f.items():s[m]+=c
    return {m:c for m,c in s.items() if c}
def scale(f,k):return {m:k*c for m,c in f.items() if k*c}
def mul(f,g):
    s=defaultdict(int)
    for m,c in f.items():
        for n,d in g.items():
            assert m&n==0
            s[m|n]+=c*d
    return {m:c for m,c in s.items() if c}
def times(fs):
    out={0:1}
    for f in fs:out=mul(out,f)
    return out
def norm(f):return sum(map(abs,f.values()))
def dot(m,z):return sum(h for i,h in enumerate(z) if m>>i&1)
def ev(f,z):return sum(c<<dot(m,z) for m,c in f.items())
def cluster(f,z,J):
    assert ev(f,z)==0 and norm(f)<2**J
    blocks=[]
    for m,c in sorted(f.items(),key=lambda mc:(dot(mc[0],z),mc[0])):
        if not blocks or dot(m,z)-dot(blocks[-1][-1][0],z)>=J:blocks.append([])
        blocks[-1].append((m,c))
    A=[];b=[]
    for block in blocks:
        assert sum(c<<dot(m,z) for m,c in block)==0
        counts['zero_clusters']+=1
        for (m,c),(n,d) in zip(block,block[1:]):
            row=[(n>>i&1)-(m>>i&1) for i in range(len(z))];rhs=dot(n,z)-dot(m,z)
            assert 0<=rhs<J and sum(q*h for q,h in zip(row,z))==rhs
            A.append(row);b.append(rhs);counts['cluster_adjacent_rows']+=1
    return A,b

# Piece data: each ordinary node has h,w, child roots; each block has hs,k, one child.
def encode(nodes,roots):
    z=[]; own=[]; slacks=[]; labels={}; polys={}; W=0
    def variable(v,charge=False):
        i=len(z);z.append(v)
        if charge:own.append(i)
        return i,{1<<i:1}
    def visit(i):
        nonlocal W
        typ,dat,cs=nodes[i]; ch=[visit(c) for c in cs]
        if typ=='mark':
            h,w=dat;_,U=variable(h,True);W+=w
            num=add(scale(mul(U,times(P for P,Q in ch)),5**w),scale(times(Q for P,Q in ch),-1))
            den=times(Q for P,Q in ch)
            labels[i]=2**h*5**w*prod(labels[c] for c in cs)-1
        else:
            hs,k=dat;assert len(ch)==1;P,Q=ch[0]
            ids=[];Us=[]
            for h in hs:
                j,U=variable(h);ids.append(j);Us.append(U)
            A=times(Us);B=add(*(times(Us[j+1:]) for j in range(len(Us))))
            j,V=variable(k*sum(hs),True);slacks.append((j,ids))
            den=mul(add(A,{0:-1}),Q)
            num=add(mul(mul(V,add(A,{0:-1})),P),scale(mul(mul(add(V,{0:-1}),B),Q),-1))
            pp=labels[cs[0]]; labels[i]=literal(pp,hs,k)[-1]
            check_word(pp,hs,k)
        assert ev(num,z)==labels[i]*ev(den,z)
        polys[i]=(num,den);return num,den
    pairs=[visit(i) for i in roots]
    P=times(p for p,q in pairs);Q=times(q for p,q in pairs)
    N=len(z);assert norm(P)<=4**N*5**W and norm(Q)<=2**len(slacks)
    assert ev(P,z)==prod(labels[i] for i in roots)*ev(Q,z)
    assert len(z)==sum(1 if typ=='mark' else len(dat[0])+1 for typ,dat,cs in nodes.values())
    counts['polynomial_piece_checks']+=len(nodes)
    return P,Q,z,own,slacks,W,labels

# Generate synthetic piece forests; integer labels not asserted prime.
for _ in range(180):
    m=rng.randrange(1,6);nodes={};tops={};parent={i:rng.choice(list(range(i+1,m))+[-1]) for i in range(m)};nextid=m
    for i in range(m):
        cs=[tops[j] for j in range(i) if parent[j]==i]
        nodes[i]=('mark',(rng.randrange(2,6),rng.randrange(0,3)),cs)
        p=i
        if rng.randrange(2):
            hs=[rng.randrange(1,9) for _ in range(rng.randrange(1,4))]
            nodes[nextid]=('block',(hs,rng.randrange(1,4)),[p]);p=nextid;nextid+=1
        tops[i]=p
    roots=[tops[i] for i in range(m) if parent[i]==-1]
    P,Q,z,own,slacks,W,labels=encode(nodes,roots);N=len(z);X=W+rng.randrange(1,4);c=X-W;Y=rng.randrange(1,3*X)
    Z={sum(1<<i for i in own):2**Y}
    G=add(scale(P,5**c),scale(mul(add(Z,{0:1}),Q),-1))
    J=2*N+3*X+3
    assert norm(G)<2**J
    # Synthetic cluster controls need not satisfy E: adjust constant exactly.
    G=add(G,{0:-ev(G,z)})
    cluster(G,z,norm(G).bit_length()+1)
    counts['synthetic_polynomial_forests']+=1

# Known exact balances, with genuine binary forests. Use a mark for every vertex and also
# a constant-block representation wherever a pure unary parent is present.
for n in (60,87360,146361946186458562560000):
    fac=sp.factorint(n);a=fac.pop(2);e=fac.pop(5);Pset=set(map(int,fac));assert all(t==1 for t in fac.values())
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in Pset)==2**(a+1)*5**e*prod(Pset)
    child={p:sorted(q for q in Pset if (p+1)%q==0) for p in Pset}
    roots=sorted(p for p in Pset if (2**a+1)%p==0);D2=set(roots);todo=roots[:]
    while todo:
        for q in child[todo.pop()]:
            assert q not in D2;D2.add(q);todo.append(q)
    D5=Pset-D2;Y=sum(val(p+1,2) for p in D5);X=e-sum(val(p+1,5) for p in D5);c=val(2**a+1,5)
    assert a-Y==sum(val(p+1,2) for p in D2)
    assert X-c==sum(val(p+1,5) for p in D2)
    counts['genuine_E_outside_H2']+=1
    if not D2:continue
    for compress in (False,True):
        nodes={}
        for p in sorted(D2):
            h,w=val(p+1,2),val(p+1,5)
            nodes[p]=('block',([h],1),child[p]) if compress and w==0 and len(child[p])==1 else ('mark',(h,w),child[p])
        P,Q,z,own,slacks,W,labels=encode(nodes,roots);N=len(z)
        assert all(labels[p]==p for p in D2)
        assert a==Y+sum(z[i] for i in own) and X==c+W
        Z={sum(1<<i for i in own):2**Y};G=add(scale(P,5**c),scale(mul(add(Z,{0:1}),Q),-1));J=2*N+3*X+3
        A,b=cluster(G,z,J)
        counts['genuine_polynomial_representations']+=1

# Exact check of bounded-coordinate support elimination in small feasible systems.
# Construct matrices with a positive first row on constrained columns, then add
# unconstrained columns (a nonnegative recession cone). Bound constrained coordinates.
for _ in range(200):
    D=rng.randrange(2,8);k=rng.randrange(1,D+1);z=[rng.randrange(0,20) for _ in range(D)]
    A=[[1 if i<k else 0 for i in range(D)]]
    A.extend([[rng.randrange(-1,2) if i<k else 0 for i in range(D)] for _ in range(rng.randrange(0,3))])
    b=[sum(q*x for q,x in zip(row,z)) for row in A];B=max(1,*map(abs,b));K=D**((D+1)//2)
    for j in range(k):
        x=list(map(Fraction,z));target=x[j]
        while True:
            support=[i for i,t in enumerate(x) if t>0]
            if not support:break
            M=sp.Matrix([[row[i] for i in support] for row in A]);null=M.nullspace()
            if not null:break
            v=[Fraction(0)]*D
            for i,t in zip(support,null[0]):v[i]=Fraction(t)
            if v[j]<0:v=[-t for t in v]
            if all(t>=0 for t in v):assert v[j]==0;v=[-t for t in v]
            assert min(v)<0
            lam=min(x[i]/(-t) for i,t in enumerate(v) if t<0)
            x=[u+lam*t for u,t in zip(x,v)];assert min(x)>=0
            assert [sum(q*t for q,t in zip(row,x)) for row in A]==b
        assert target<=x[j]<=B*K
        counts['support_elimination_checks']+=1

print(json.dumps(dict(sorted(counts.items())),indent=2))
