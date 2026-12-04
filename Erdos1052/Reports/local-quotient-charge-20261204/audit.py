from fractions import Fraction as F
from math import prod
from random import Random
from collections import Counter
import json
from sympy import factorint, isprime

rng=Random(1052)
counts=Counter()

def val(n,p):
    k=0
    while n%p==0:
        k+=1; n//=p
    return k,n

# Nodes indexed in postorder: each child has a smaller index.
# For synthetic controls, labels need not be primes or distinct.
def cut(nodes,roots,T):
    C=sum(h for h,w,ch,p in nodes); W=sum(w for h,w,ch,p in nodes)
    Q=prod(nodes[i][3] for i in roots)
    marked=[]; direct=[]
    for h,w,ch,p in nodes:
        b=w>=T or any(marked[j] for j in ch)
        marked.append(b)
        direct.append(2**h*5**w*prod(direct[j] for j in ch)-(0 if b else 1))
    U=[i for i,b in enumerate(marked) if b]
    boundary=[i for i in roots if not marked[i]]+[j for i in U for j in nodes[i][2] if not marked[j]]
    high=sum(w for h,w,ch,p in nodes if w>=T)
    low=W-high
    A=2**sum(nodes[i][0] for i in U)*5**sum(nodes[i][1] for i in U if nodes[i][1]<T)*prod(nodes[j][3] for j in boundary)
    FU=prod(F(nodes[i][3]+1,nodes[i][3]) for i in U)
    assert Q*FU==A*5**high==prod(direct[i] for i in roots)
    assert A<=2**C*5**low
    assert all(nodes[i][3]+1>=2*5**T for i in U)
    if U: assert A%2==0
    if FU<2: assert FU-1<F(C,5**T)
    return A,high,low,FU,Q,C

for _ in range(2200):
    N=rng.randint(1,14); parent=[None]*N
    for i in range(N-1):
        if rng.randrange(4): parent[i]=rng.randrange(i+1,N)
    children=[[] for i in range(N)]
    for i,p in enumerate(parent):
        if p is not None: children[p].append(i)
    roots=[i for i,p in enumerate(parent) if p is None]
    nodes=[]
    for ch in children:
        h=rng.randint(1,8); w=rng.choice([0,0,0,1,2,4,7,12,24])
        if not ch and h==1 and w==0: h=2
        p=2**h*5**w*prod(nodes[j][3] for j in ch)-1
        assert p>=3 and p%2
        nodes.append((h,w,ch,p))
    for T in sorted({1,2,3,5,10,25}|{w for h,w,ch,p in nodes if w}):
        cut(nodes,roots,T); counts['synthetic_cut_identities']+=1
    counts['synthetic_forests']+=1

# Exact small ordinary closures; factorint only searches for factors.
# Reject unresolved composite factors; every factor checked by isprime,
# and the product checked exactly. Values in this audit are below 2^64.
def exact_factors(n):
    f=factorint(n,limit=100000)
    if prod(p**j for p,j in f.items())!=n or not all(p<2**64 and isprime(p) for p in f):
        return None
    return f

def closure(Q):
    f=exact_factors(Q)
    if f is None: return None,'incomplete'
    if any(p in (2,5) or j!=1 for p,j in f.items()): return None,'collision'
    nodes=[]; seen=set()
    def rec(p):
        if p in seen: raise ValueError('collision')
        seen.add(p); h,z=val(p+1,2); w,z=val(z,5)
        fac=exact_factors(z)
        if fac is None: raise ValueError('incomplete')
        if any(j!=1 for j in fac.values()): raise ValueError('collision')
        ch=[rec(q) for q in sorted(fac)]
        i=len(nodes); nodes.append((h,w,ch,p)); return i
    try: roots=[rec(p) for p in sorted(f)]
    except ValueError as err: return None,str(err)
    if prod(F(p+1,p) for h,w,ch,p in nodes)>=2: return None,'abundance'
    return (nodes,roots),'accepted'

examples=[]
for m in range(1,15):
    for r in range(3,20,2):
        n=m*r; Q,rem=divmod(5**n+1,5**m+1)
        assert rem==0 and Q%2==1 and Q%5!=0
        if Q.bit_length()>57: continue
        cfg,status=closure(Q); counts['quotients_'+status]+=1
        if cfg is None: continue
        nodes,roots=cfg; D=n-m; f=F(Q,5**D); S=F(5**m,5**m+1)
        assert f==F(5**n+1,5**n)/F(5**m+1,5**m)
        ws=sorted(w for h,w,ch,p in nodes if w); c=sum(h for h,w,ch,p in nodes); k=len(ws); B=c+1
        assert 5**B>4*(c+1)*2**c
        for T in sorted(set(ws)|{1,n+1,max(ws,default=0)+1}):
            A,high,low,FU,_,_=cut(nodes,roots,T)
            V=F(A)*F(5)**(high-D)
            assert V==f*FU and V!=1 and V!=S
            assert abs(V-1)>=F(1,2*A)
            assert abs(V-S)>=F(1,4*A*5**m)
            assert abs(V-1)<F(1,5**m)+F(c,5**T)
            assert abs(V-S)<F(1,5**n)+F(c,5**T)
            assert min(m,T)<B+low and min(n,T)<m+B+low
            counts['actual_quotient_cuts']+=1
        assert n<2**(k+1)*(c+1)<=4*c*2**k
        examples.append({'m':m,'n':n,'c':c,'k':k})

# Synthetic composite-label closures with the exact cyclotomic quotient.
# A residual odd factor is kept as one child rather than factored into primes.
# This gives extra arithmetic controls with positive w, not true prime forests.
for m in range(1,22):
    for r in range(3,24,2):
        n=m*r; Q=(5**n+1)//(5**m+1); nodes=[]
        def rec_grouped(p):
            h,z=val(p+1,2); w,z=val(z,5)
            ch=[] if z==1 else [rec_grouped(z)]
            assert p>=3 and p%2==1 and p%5!=0
            j=len(nodes); nodes.append((h,w,ch,p)); return j
        roots=[rec_grouped(Q)]
        if prod(F(p+1,p) for h,w,ch,p in nodes)>=2: continue
        c=sum(h for h,w,ch,p in nodes); ws=sorted(w for h,w,ch,p in nodes if w); k=len(ws)
        f=F(Q,5**(n-m)); R=F(5**m,5**m+1)
        for T in sorted(set(ws)|{1,n+1,max(ws,default=0)+1}):
            A,high,low,FU,_,_=cut(nodes,roots,T)
            V=F(A)*F(5)**(high-(n-m))
            assert V==f*FU and V!=1 and V!=R
            assert abs(V-1)>=F(1,2*A) and abs(V-R)>=F(1,4*A*5**m)
            assert min(m,T)<c+1+low and min(n,T)<m+c+1+low
            counts['grouped_quotient_cuts']+=1
        assert n<2**(k+1)*(c+1)
        counts['grouped_quotients']+=1
        if k: counts['grouped_quotients_positive_w']+=1

# Independent integer checks of the two-threshold lemma.
# The conditions are only an abstract arithmetic relaxation of a forest.
for _ in range(45000):
    C=rng.randint(1,50); B=C+1; k=rng.randrange(11)
    ws=sorted(rng.randrange(1,10000) for _ in range(k))
    m=rng.randrange(1,10000); n=m*rng.randrange(3,60,2)
    S=0; ok=True
    for w in ws:
        ok &= min(m,w)<B+S and min(n,w)<m+B+S
        S+=w
    ok &= m<B+S and n<m+B+S
    if ok:
        assert n<2**(k+1)*B
        counts['switching_compatible']+=1
    counts['switching_trials']+=1
# Construct valid recurrences intentionally, not only random rejection trials.
for _ in range(8000):
    B=rng.randrange(2,100); k=rng.randrange(11); i=rng.randrange(k+1)
    S=0; ws=[]
    for j in range(i):
        w=rng.randrange(max(1,ws[-1] if ws else 1),B+S); ws.append(w); S+=w
    m=rng.randrange(1,B+S)
    for j in range(i,k):
        w=rng.randrange(max(1,ws[-1] if ws else 1),m+B+S); ws.append(w); S+=w
    n=rng.randrange(1,m+B+S)
    if n<=m: continue
    S=0
    if not all(min(m,w)<B+sum(ws[:j]) and min(n,w)<m+B+sum(ws[:j]) for j,w in enumerate(ws)): continue
    assert n<2**(k+1)*B
    counts['switching_constructed']+=1

# All integer checks of the divisor-chain product inequality, plus a
# conservative log-square corollary with floor/ceiling bit lengths.
primes=[3,5,7,11,13,17,19,23,29,31,37]
def floor_log_ratio(n,d):
    if n<d: return -1
    z=n.bit_length()-d.bit_length()
    return z if d*2**z<=n else z-1
for _ in range(2600):
    L=rng.randint(1,28); mult=sorted(rng.choices(primes,k=L),reverse=True); b=rng.choice([1,2,4]); e=b; C=[]; ks=[]; es=[]
    for q in mult:
        e*=q; es.append(e)
        # Generate costs meeting n<4c 2^k, c>=k, not actual forests.
        k=rng.randint(0,e.bit_length()+3); c=max(1,k,e//(4*2**k)+1)+rng.randrange(5)
        assert e<4*c*2**k; C.append(c); ks.append(k)
    H=1+sum(C); K=sum(ks); Q=max(mult)
    for l in {1,L,rng.randint(1,L)}:
        assert l**l*e**l<(4*H)**l*2**K*Q**(l*(l-1)//2)
        counts['chain_product_checks']+=1
    A=max(0,floor_log_ratio(e,4*H)); B=(Q-1).bit_length()
    assert A*A<=2*K*B
    counts['chain_log_square_checks']+=1

print(json.dumps({'counts':dict(sorted(counts.items())), 'examples':examples},sort_keys=True))
