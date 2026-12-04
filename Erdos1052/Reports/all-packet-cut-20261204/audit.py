from fractions import Fraction as F
from itertools import product
from math import prod, gcd
from collections import Counter
from random import Random
import json
from sympy import factorint, isprime

C=Counter(); rng=Random(1052)

def divs(n): return [d for d in range(1,n+1) if n%d==0]
def rad(n): return prod(factorint(n))
def phi(n): return sum(gcd(i,n)==1 for i in range(1,n+1))
def phi2d(x,d):
    A={}
    for j in divs(d):
        A[j],rem=divmod(x**j+1,prod(A[k] for k in A if j%k==0))
        assert rem==0
    return A[d]
def vp(n,p):
    a=0
    while n%p==0: a+=1; n//=p
    return a,n

def forest(Q,grouped):
    c0,Q0=vp(Q,2); assert Q0%5!=0
    nodes=[]; seen=set()
    def factors(n):
        if n==1: return []
        if grouped: return [n]
        fs=factorint(n)
        if any(v!=1 for v in fs.values()): raise ValueError('collision')
        assert prod(fs)==n and all(p<2**64 and isprime(p) for p in fs)
        return sorted(fs)
    def rec(p):
        if p in seen: raise ValueError('collision')
        seen.add(p); h,x=vp(p+1,2); w,x=vp(x,5)
        children=[rec(q) for q in factors(x)]
        i=len(nodes); nodes.append((h,w,children,p)); return i
    try: roots=[rec(p) for p in factors(Q0)]
    except ValueError: return None
    if prod(F(p+1,p) for h,w,ch,p in nodes)>=2: return None
    return c0,nodes,roots

def cut_check(Q,D,m,cfg):
    c0,nodes,roots=cfg
    c=c0+sum(h for h,w,ch,p in nodes); assert c>=1
    ws=Counter(w for h,w,ch,p in nodes if w)
    f=F(Q,5**D); W=sum(w*n for w,n in ws.items()); k=sum(ws.values())
    for T in sorted(set(ws)|{1,m+1,max(ws,default=0)+1}):
        mark=[]; evaluate=[]
        for h,w,ch,p in nodes:
            high=w>=T or any(mark[j] for j in ch)
            mark.append(high)
            evaluate.append(2**h*5**w*prod(evaluate[j] for j in ch)-(0 if high else 1))
        U=[i for i,x in enumerate(mark) if x]
        boundary=[i for i in roots if not mark[i]]+[j for i in U for j in nodes[i][2] if not mark[j]]
        hi=sum(w*n for w,n in ws.items() if w>=T); lo=W-hi
        A=2**(c0+sum(nodes[i][0] for i in U))*5**sum(nodes[i][1] for i in U if nodes[i][1]<T)*prod(nodes[j][3] for j in boundary)
        FU=prod(F(nodes[i][3]+1,nodes[i][3]) for i in U)
        assert Q*FU==A*5**hi==2**c0*prod(evaluate[i] for i in roots)
        assert A<=2**c*5**lo and (not U or A%2==0)
        assert all(nodes[i][3]+1>=2*5**T for i in U) and FU-1<F(c,5**T)
        V=F(A)*F(5)**(hi-D)
        assert V==f*FU and V!=1 and V.denominator<=2*A
        assert abs(V-1)>=F(1,2*A) and abs(V-1)<F(2,5**m)+F(2*c,5**T)
        assert min(m,T)<c+1+lo
        C['cut_identities']+=1
    assert m<(c+1)*prod(n+1 for n in ws.values())<=(c+1)*2**k

# Independent cyclotomic recursion and exact real-cut controls.
for B,d in product(range(1,7),range(1,60,2)):
    Q=phi2d(5**B,d); D=B*phi(d); m=B*d//rad(d); f=F(Q,5**D)
    assert Q>2 and Q%5!=0 and Q%4!=0
    assert F(3,4)<=f<=F(4,3) and 0<abs(f-1)<F(2,5**m)
    C['five_normalizations']+=1
    cfg=forest(Q,True)
    if cfg:
        cut_check(Q,D,m,cfg); C['synthetic_forests']+=1
        if any(w for h,w,ch,p in cfg[1]): C['synthetic_positive_w']+=1
    if Q.bit_length()<=52:
        cfg=forest(Q,False)
        if cfg: cut_check(Q,D,m,cfg); C['prime_forests']+=1
        else: C['prime_forests_rejected']+=1

for B,d in product((1,2,3),range(1,18,2)):
    for qs in ((3,),(5,),(7,),(3,5),(3,7),(5,7)):
        if any(d%q==0 for q in qs): continue
        inds=[d*prod(q for q,x in zip(qs,mask) if x) for mask in product((0,1),repeat=len(qs))]
        assert prod(phi2d(5**B,i) for i in inds)==phi2d(5**(B*prod(qs)),d)
        C['multi_pair_identities']+=1

# All subset groupings; compare actual grouping and independent exponent sums.
for js in product(range(1,5),repeat=3):
    ps=(3,5,7); t=prod(j+1 for j in js)
    vectors=list(product(*(range(j+1) for j in js)))
    for select in product((0,1),repeat=3):
        groups={}
        for v in vectors:
            key=tuple(-1 if s and i<=1 else i for s,i in zip(select,v))
            groups.setdefault(key,[]).append(v)
        g=prod(j if s else j+1 for j,s in zip(js,select)); assert len(groups)==g
        actual=[0]*3
        for key,members in groups.items():
            assert len(members)==2**key.count(-1)
            for h,i in enumerate(key): actual[h]+=1 if i==-1 else max(0,i-1)
        for h,(j,s) in enumerate(zip(js,select)):
            expected=F(1+j*(j-1)//2,j) if s else F(j*(j-1),2*(j+1))
            assert actual[h]==g*expected
        C['all_subset_groupings']+=1
for r in range(1,101):
    for j in range(1,201):
        beta=F(j*(j-1),2*(j+1)); delta=F(1,2)+F(1,j*(j+1))
        assert beta+delta/r>=F(j,max(4,r)); C['coefficient_checks']+=1

# Exact AM-GM and grouped charge controls (abstract, not solutions).
for _ in range(2500):
    g=rng.randrange(1,25); s=rng.randrange(0,10)
    ns=[[rng.randrange(0,5) for _ in range(s)] for _ in range(g)]
    cs=[max(1,sum(row))+rng.randrange(10) for row in ns]
    H=sum(cs); K=sum(map(sum,ns)); Ns=[sum(row[i] for row in ns) for i in range(s)]
    ms=[rng.randrange(1,(c+1)*prod(n+1 for n in row)) for c,row in zip(cs,ns)]
    assert g**g*prod(ms)<(H+g)**g*2**K
    assert g**(g*(s+1))*prod(ms)<(H+g)**g*prod((N+g)**g for N in Ns)
    C['grouped_charge_products']+=1

# Binary normalization: separate the v=1 factor and bound the odd tail.
for m,d in product(range(2,22,2),range(1,52,2)):
    R=rad(d); Q=phi2d(2**m,R); f=F(Q,2**(m*phi(R))); x=F(1,2**m)
    eps=(-1)**len(factorint(R)); tail=x**3/(1-x*x)
    assert (1+x)**eps*(1-tail)<=f<=(1+x)**eps/(1-tail)
    assert 0<abs(f-1)<2*x
    if eps==1: assert 1<f<1/(1-x)
    else: assert 1+x/2<1/f<1/(1-x)
    C['binary_normalizations']+=1

# Parity counts for effective odd parts (v3(s)<=1).
def parity_count(ps,js):
    plus,minus=1,0
    for p,j in zip(ps,js):
        a=sum(pow(p,max(0,i-1),3)==1 for i in range(j+1)); z=j+1-a
        assert a>=z and all(pow(p,max(0,i-1),3) in (1,2) for i in range(j+1))
        plus,minus=plus*a+minus*z,plus*z+minus*a
    assert plus>=minus
    return plus
for j3,j5,j7,j11 in product(range(2),range(5),range(5),range(5)):
    ps=(3,5,7,11); js=(j3,j5,j7,j11)
    actual=sum(prod(pow(p,max(0,i-1),3) for p,i in zip(ps,v))%3==1 for v in product(*(range(j+1) for j in js)))
    assert actual==parity_count(ps,js); C['binary_parity_enumerations']+=1

alphabet=(3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101)
for _ in range(5000):
    ps=sorted(rng.sample(alphabet,rng.randint(1,len(alphabet))))
    js=[1 if p==3 else rng.randint(1,60) for p in ps]
    t=prod(j+1 for j in js)
    if t<65536: continue
    L=t.bit_length()-1; q=ps[-1]; j=js[-1]
    if q>=L:
        tv=t//(j+1); good=parity_count(ps[:-1],js[:-1]); n=tv+((j-1)//2)*good
        assert 4*n>=t; C['binary_large_prime_packings']+=1
    else:
        good=parity_count(ps,js); low=0
        for m in range(2,L,2):
            if m%3!=2: continue
            z=m//2; ways=1
            for p,j in zip(ps,js):
                f,z=vp(z,p)
                if f==0: ways*=2
                elif f>=j: ways=0
            if z==1: low+=ways
        assert 4*low<=t and 4*(good-low)>=t
        C['binary_small_prime_packings']+=1

# Threshold arithmetic and the rational lattice gap for positive five-cost.
for c in range(1,101):
    assert 5**(c+1)>4*(c+1)*2**c
    for z in range(-3*c-2,3):
        T=F(5**c)*F(2)**z
        assert T!=1 and abs(T-1)>F(1,2*5**c)
        C['binary_lattice_gaps']+=1
for L in range(16,501):
    assert 16*L*L<=2**L; C['packing_thresholds']+=1
print(json.dumps(dict(sorted(C.items())),sort_keys=True))
