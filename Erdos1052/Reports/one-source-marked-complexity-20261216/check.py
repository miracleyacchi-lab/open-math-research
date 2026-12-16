from fractions import Fraction as Q
from math import prod

def fac(n):
    d=2; f={}
    while d*d<=n:
        while n%d==0:
            f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1:f[n]=f.get(n,0)+1
    return f

def path(s,l):return [(s-1)*2**i+1 for i in range(l+1)]
def A(s,l):return Q((s+1)*2**l,(s-1)*2**l+1)
def limit(s):return Q(s+1,s-1)
def abundance(P):return prod((Q(p+1,p) for p in P),start=Q(1))
def chains(P,S):
    P=set(P); parent={}; children={}; mult={}
    for p in P:
        f=fac(p+1); ch=[r for r in f if r not in S]
        if any(r not in P or f[r]!=1 or r in parent for r in ch):return None
        children[p]=ch; mult[p]=(p+1)//prod(ch)
        for r in ch:parent[r]=p
    mark={p for p in P if len(children[p])!=1 or mult[p]!=2}
    out=[]
    for s in sorted(mark):
        z=s; l=0
        while z in parent and parent[z] not in mark:
            z=parent[z]; l+=1
        assert z==path(s,l)[-1]
        assert l<s-1
        out.append((s,l))
    assert sorted(p for s,l in out for p in path(s,l))==sorted(P)
    assert abundance(P)==prod((A(s,l) for s,l in out),start=Q(1))
    return out

def approx(ps,b,B):
    if any(b<t<=B for s,l in ps for t in ((s).bit_length(),l)):return None
    # ceil(log2(s+1)) = bit_length(s)
    G=prod((Q(1) if s+1>2**B else limit(s) if l>B else A(s,l) for s,l in ps),start=Q(1))
    F=prod((A(s,l) for s,l in ps),start=Q(1)); N=len(ps)
    assert max(G.numerator,G.denominator)<=2**(2*N*b)
    if 8*N<=2**B:
        T=F*(1+Q(1,2**(B+1)))
        assert abs(T/G-1)<Q(16*(N+1),2**B)
    return G

c=0
for s in range(3,102,2):
    for l in range(13):
        assert abundance(path(s,l))==A(s,l)
        assert A(s,l)<limit(s)
        c+=1
print('chain identities',c)
c=0
for S in ({2,5},{2,7},{2,3,5}):
    for root in range(3,5000,2):
        if root in S or fac(root)!={root:1}:continue
        P=set(); todo=[root]
        while todo:
            p=todo.pop()
            if p in P:continue
            P.add(p); todo.extend(r for r in fac(p+1) if r not in S)
        ps=chains(P,S)
        if ps is None:continue
        for b in range(1,13):
            B=b+2; G=approx(ps,b,B)
            if G is None:continue
            if 3 not in S and G!=1:assert any(r not in S for r in fac(G.denominator))
            c+=1
print('closure/approximation certificates',c)
c=0
for fs in ({2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},{2:6,3:1,5:1,7:1,13:1},{2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}):
    n=prod(p**e for p,e in fs.items()); assert prod(p**e+1 for p,e in fs.items())==2*n
    S={p for p,e in fs.items() if p==2 or e>=2}; P=set(fs)-S
    own={}
    for q,e in fs.items():
        for p,v in fac(q**e+1).items():
            if p in P:assert v==1 and p not in own; own[p]=q
    for q in S:
        D=set()
        for p in P:
            r=p
            while r in P:r=own[r]
            if r==q:D.add(p)
        assert chains(D,S) is not None
        C=Q((q**fs[q]+1)*prod(p+1 for p in D),prod(D)); assert C.denominator==1
        T=abundance(D)*(1+Q(1,q**fs[q])); assert T==C/q**fs[q]
        if len(S)>1:assert 1<T<2 and set(fac(T.denominator))=={q}
        c+=1
print('actual UPN source identities',c)
C=4*30**6*3**5*8
assert 16*(C+1)<10**14
print('constant check',16*(C+1))
