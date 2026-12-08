"""Finite exact regression for compressed binary source theorem, not proof of H2."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import prod, gcd, factorial
from random import Random
import json
import sympy as sp

RNG=Random(105220261208)
COUNTS=Counter()

def norm(p): return sum(abs(c) for c in p.values())
def add(*ps):
    r=defaultdict(int)
    for p in ps:
        for i,c in p.items(): r[i]+=c
    return {i:c for i,c in r.items() if c}
def scale(p,c): return {i:c*v for i,v in p.items() if c*v}
def mul(p,q):
    r=defaultdict(int)
    for i,c in p.items():
        for j,d in q.items():
            assert not (i&j), 'not multiaffine'
            r[i|j]+=c*d
    return {i:c for i,c in r.items() if c}
def times(ps):
    p={0:1}
    for q in ps:p=mul(p,q)
    return p
def dot(mask,x): return sum(t for i,t in enumerate(x) if mask>>i&1)
def evaluate(p,x): return sum(c*(1<<dot(k,x)) for k,c in p.items())
def v(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k

def clusters(G,x,J):
    if not G:return [],[]
    assert norm(G)<2**J and evaluate(G,x)==0
    parts=[]
    for m,c in sorted(G.items(),key=lambda t:(dot(t[0],x),t[0])):
        if not parts or dot(m,x)-dot(parts[-1][-1][0],x)>=J: parts.append([])
        parts[-1].append((m,c))
    A=[]; B=[]
    for p in parts:
        assert sum(c*2**dot(m,x) for m,c in p)==0
        COUNTS['zero_clusters']+=1
        for (m,c),(n,d) in zip(p,p[1:]):
            r=[(n>>i&1)-(m>>i&1) for i in range(len(x))]
            b=dot(n,x)-dot(m,x)
            assert 0<=b<J and sum(r[i]*x[i] for i in range(len(x)))==b
            A.append(r);B.append(b);COUNTS['cluster_adjacent_rows']+=1
    return A,B

def compress(children,h,w,roots,optional=()):
    """Build sparse multiaffine polynomial for a finite rooted forest."""
    mark={p for p in children if len(children[p])!=1 or h[p]!=1 or w[p]!=0}|set(optional)
    # Walk down each unit chain to its first marked vertex.
    def walk(p):
        ell=0
        while p not in mark:
            ell+=1;p=children[p][0]
        return p,ell
    root_groups=[walk(p) for p in roots]
    ch={p:[walk(q) for q in children[p]] for p in mark}
    x=[]; info=[]; result={}; m=len(mark)
    def group(p,ell):
        # tree is disjoint, so each marked vertex visited once
        kids=[group(q,l) for q,l in ch[p]]
        i=len(x);x.append(h[p]);info.append((p,'h'))
        P=add(mul({1<<i:5**w[p]},times(kids)),{0:-1})
        pp=P
        if ell:
            j=len(x);x.append(ell);info.append((p,'ell'))
            pp=add(mul({1<<j:1},add(P,{0:-1})),{0:1})
        result[p]=(P,pp,ell)
        return pp
    top=times(group(p,l) for p,l in root_groups)
    assert sum(x)==sum(h.values()) and len(result)==m and len(x)<=2*m
    return top,x,info,result,m

def check_polytope(A,B,x,J):
    d=len(x)
    if not d:return
    AA=sp.Matrix(A)
    if not A: AA=sp.zeros(0,d)
    bb=sp.Matrix(B)
    # Exact test of {u>=0, Au=0, sum u=1}; enumerate supports of BFS.
    # Every nonempty bounded polytope has a basic feasible point.
    M=AA.col_join(sp.ones(1,d)); target=sp.zeros(AA.rows,1).col_join(sp.ones(1,1))
    for k in range(1,min(M.rank(),d)+1):
        for inds in combinations(range(d),k):
            N=M[:,list(inds)]
            if N.rank()!=k:continue
            sol=sp.linsolve((N,target))
            if sol:
                y=next(iter(sol))
                assert not all(t>=0 for t in y),'nonnegative kernel'
            COUNTS['exact_normalized_kernel_supports']+=1
    # Enumerate all feasible basic points and test the Hadamard bound exactly.
    rank=AA.rank()
    maximum=sp.Integer(0)
    for k in range(1,min(rank,d)+1):
        for inds in combinations(range(d),k):
            N=AA[:,list(inds)]
            if N.rank()!=k:continue
            sol=sp.linsolve((N,bb))
            if sol:
                y=next(iter(sol))
                if all(t>=0 for t in y):
                    assert all(t*t<=J*J*k**k for t in y)
                    maximum=max(maximum,sum(y))
                    COUNTS['exact_feasible_basis_points']+=1
    assert sum(x)<=maximum
    assert sum(x)**2<=J*J*d**(d+2)
    COUNTS['exact_bounded_cluster_polytopes']+=1

for n in (60,87360,146361946186458562560000):
    fac=sp.factorint(n);a=fac.pop(2);e=fac.pop(5);P=sorted(int(p) for p in fac)
    assert all(vv==1 for vv in fac.values())
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    children={p:[q for q in P if (p+1)%q==0] for p in P}
    h={p:v(p+1,2) for p in P};w={p:v(p+1,5) for p in P}
    roots=[p for p in P if (2**a+1)%p==0]
    R=set(roots);stack=list(roots)
    while stack:
        for q in children[stack.pop()]:
            assert q not in R;R.add(q);stack.append(q)
    D5=set(P)-R;Y=sum(h[p] for p in D5);X=e-sum(w[p] for p in D5);c=v(2**a+1,5)
    assert X>=1 and 1<=Y<3*X
    assert a==Y+sum(h[p] for p in R) and X==c+sum(w[p] for p in R)
    assert Fraction(5**X,2**Y)*Fraction(2**a,2**a+1)==prod(Fraction(p+1,p) for p in R)
    COUNTS['genuine_E_controls_outside_H2']+=1
    if not R:
        assert a==Y;COUNTS['empty_binary_forest_controls']+=1;continue
    C={p:children[p] for p in R};H={p:h[p] for p in R};W={p:w[p] for p in R}
    optional=[p for p in R if len(C[p])==1 and H[p]==1 and W[p]==0]
    # All possible subsets of unit vertices additionally marked.
    for mask in range(2**len(optional)):
        more=[p for i,p in enumerate(optional) if mask>>i&1]
        Q,x,info,data,m=compress(C,H,W,roots,more);d=len(x)
        assert evaluate(Q,x)==prod(roots)
        for p,(lo,hi,ell) in data.items():
            assert evaluate(lo,x)==p and evaluate(hi,x)==2**ell*(p-1)+1
            COUNTS['compressed_label_checks']+=1
        G=add(scale(Q,5**c),{(1<<d)-1:-2**Y},{0:-1})
        J=2*m+3*X+3
        assert norm(G)<=4**m*5**X+2**Y+1<2**J
        A,B=clusters(G,x,J);check_polytope(A,B,x,J)
        assert (a-Y)**2<=(2*m)**(2*m+2)*J**2
        COUNTS['genuine_compressed_shapes']+=1

# Multiaffine construction, norm and telescoping controls on arbitrary integer-labelled forests.
for _ in range(180):
    m=RNG.randint(1,7)
    # 'base' vertices 0..m-1 with parent index larger than child.
    ch={i:[] for i in range(m)};roots=[]
    for i in range(m):
        p=RNG.choice(list(range(i+1,m))+[-1])
        if p<0:roots.append(i)
        else:ch[p].append(i)
    h={i:RNG.randint(2,6) for i in ch};w={i:RNG.randint(0,3) for i in ch}
    # Here every vertex is a mark, no runs in original representation;
    # explicitly construct unit chains with fresh indices.
    lengths={i:RNG.randint(0,3) for i in range(m)}
    nc={i:[] for i in range(m)};nh=h.copy();nw=w.copy();tops={};j=m
    for i in range(m):
        p=i
        for _l in range(lengths[i]):
            nc[j]=[p];nh[j]=1;nw[j]=0;p=j;j+=1
        tops[i]=p
    for i in range(m):nc[i]=[tops[k] for k in ch[i]]
    rr=[tops[i] for i in roots]
    Q,x,info,data,k=compress(nc,nh,nw,rr)
    assert k==m
    labels={}
    def val(i):
        if i not in labels:labels[i]=2**nh[i]*5**nw[i]*prod(val(j) for j in nc[i])-1
        return labels[i]
    r=prod(val(i) for i in rr)
    assert evaluate(Q,x)==r and norm(Q)<=4**m*5**sum(nw.values())
    assert Fraction(2**sum(nh.values())*5**sum(nw.values()),r)==prod(Fraction(p+1,p) for p in labels.values())
    for i,(p,top,ell) in data.items():
        assert evaluate(p,x)==labels[i]
        assert evaluate(top,x)==2**ell*(labels[i]-1)+1
    COUNTS['synthetic_compressed_forests']+=1
    COUNTS['synthetic_compressed_marks']+=m
    # Verify exact zero-cluster split independently of a genuine source equality.
    d=len(x);Y=RNG.randrange(1,8);c=RNG.randrange(0,3)
    G=add(scale(Q,5**c),{(1<<d)-1:-2**Y})
    G=add(G,{0:-evaluate(G,x)})
    J=norm(G).bit_length()+1
    clusters(G,x,J)
    COUNTS['synthetic_cluster_systems']+=1

# Negative control: q=9 (not prime), c=0,X=1,Y=2,h=1,w=1.
# A unit run above q produces R=2^(ell+3)+1; exact source identities hold
# algebraically for every ell but not for an ordinary prime forest.
for ell in range(1,101):
    q=9;a=ell+3;p=2**ell*(q-1)+1
    assert p==2**a+1
    assert Fraction(10,9)*Fraction(2**ell*q,p)==Fraction(5*2**a,4*(2**a+1))
    COUNTS['composite_start_nonnegative_ray_controls']+=1
# Fermat-form q primality obstruction, verified by elementary divisibility.
for u in range(1,201):
    q=2**u+1
    if u%2:
        if u==1:assert 2*q-1==5
        else:assert q>3 and q%3==0
    else:assert 2*q-1>3 and (2*q-1)%3==0
    COUNTS['fermat_start_obstruction_controls']+=1
print(json.dumps(dict(sorted(COUNTS.items())),indent=2))
