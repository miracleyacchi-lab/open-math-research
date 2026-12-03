"""Exact regression for the frontier-sensitive tail and exponent gap.
Finite test forests do not constitute an exhaustive search of H2.
Python 3.10+ standard library only.
"""
from fractions import Fraction as Q
from math import isqrt, prod
from pathlib import Path
import json, random

HERE=Path(__file__).resolve().parent

def prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    return all(n % j for j in range(3,isqrt(n)+1,2))

def split(n):
    h=t=0
    while n%2==0: n//=2;h+=1
    while n%5==0: n//=5;t+=1
    return h,t,n

def fl5(n):
    assert n>=1
    k=0
    while 5**(k+1)<=n:k+=1
    return k

def fl2(n):
    assert n>=1
    return n.bit_length()-1

def tail_bound(B,r):
    k=fl5(B+1)
    return Q(2*r,B)+Q(8*(k+1)+5,B+1)

def bounded_transfer_tail(B,r,W):
    return Q(2*(r+W),B)+Q(8,B+1)

def root_data(P,edges,B):
    S={p for p in P if p<=B}
    children={q for p in S for q in edges[p]}
    assert children<=S
    roots=S-children
    H=sum(split(p+1)[0] for p in S)
    W=sum(split(p+1)[1] for p in S)
    R=prod(roots)
    N=2**H*5**W
    F=prod((Q(p+1,p) for p in S),start=Q(1))
    assert F==Q(N,R)
    return S,roots,N,R,F,H,W

# Build genuine finite prime forests, with no duplicate ordinary supply.
# The numeric limits in this generator are regression limits only.
rng=random.Random(105220261202)
forest_rows=[]
leaf_pool=sorted({2**h*5**t-1 for h in range(1,13) for t in range(4)
                  if 2**h*5**t-1 not in (2,5) and prime(2**h*5**t-1)})
M=[2**h*5**t for h in range(1,9) for t in range(3)]
for i in range(240):
    chosen=rng.sample(leaf_pool,rng.randint(1,min(12,len(leaf_pool))))
    P=set(chosen); roots=set(chosen); edges={p:[] for p in chosen}
    for j in range(140):
        if not roots: break
        children=rng.sample(sorted(roots),rng.randint(1,min(3,len(roots))))
        p=rng.choice(M)*prod(children)-1
        if p>2_000_000 or p in P or p in (2,5) or not prime(p): continue
        assert split(p+1)[2]==prod(children)
        P.add(p);edges[p]=sorted(children);roots.difference_update(children);roots.add(p)
    forest_rows.append(sorted(P))
# Complete ordinary support of the fifth known UPN, a=18,e=4 (not H2).
P0=[3,7,11,13,19,37,79,109,157,313]
forest_rows.append(P0)
(HERE/'forests.json').write_text(json.dumps(forest_rows,separators=(',',':'))+'\n')

counts={'forests':0,'cutoffs':0,'path_checks':0,'anchored_paths':0,'outside_leaf_paths':0,'total_gap':0,'discrete_e':0,'uniform_a':0,'transfer_X':0,'binary_gap':0}
for P in forest_rows:
    S=set(P);edges={}
    for p in P:
        h,t,d=split(p+1)
        edges[p]=[q for q in P if d%q==0]
        assert prime(p) and h>=1 and prod(edges[p])==d and all(q<p for q in edges[p])
    C=[q for children in edges.values() for q in children]
    assert len(C)==len(set(C))
    counts['forests']+=1
    cutoffs=sorted({3,4,5,7,10,100,1000,*[2**m for m in range(2,22)],*[p-1 for p in P if p>=5],*P})
    for B in cutoffs:
        prefix,Rt,N,R,F,H,W=root_data(P,edges,B)
        outside=S-prefix
        exact=sum((Q(1,p) for p in outside),Q(0))
        U=tail_bound(B,len(Rt))
        W_rem=sum(split(p+1)[1] for p in outside)
        assert exact<=U and exact<=bounded_transfer_tail(B,len(Rt),W_rem)
        # Construct selected-child path partition explicitly.
        up={};starts=[];anchors=[];leaf_starts=[]
        for p in sorted(outside):
            cs=edges[p]
            if cs:
                q=min(cs)
                if q in outside: up[q]=p
                else:
                    assert q in Rt
                    anchors.append(q);starts.append(p)
            else: starts.append(p);leaf_starts.append(p)
        assert len(anchors)==len(set(anchors))<=len(Rt)
        visited=set()
        for start in starts:
            p=start; path=[]
            while True:
                assert p not in visited
                visited.add(p);path.append(p)
                if p not in up:break
                new=up[p];assert new>=2*p-1;p=new
            val=sum((Q(1,p) for p in path),Q(0))
            assert val<=Q(2,start-1)
            if start in leaf_starts:assert val<=Q(4,start+1)
            else:assert val<=Q(2,B)
            counts['path_checks']+=1
        assert visited==outside
        counts['anchored_paths']+=len(anchors);counts['outside_leaf_paths']+=len(leaf_starts)
        counts['cutoffs']+=1

# Uniform exact gap, no smoothness or primality assumption needed here.
for R in range(1,81):
    for N in range(1,2*R):
        d=2*R-N
        em=1
        while d*5**em<=N:em+=1
        for e in range(em,13):
            T=Q(2*5**e,5**e+1); F=Q(N,R); u=d*5**e-N
            G=T-F
            assert G==Q(d*u,R*(u+2*R))>=Q(d,R*(2*R+1))
            assert G>=Q(2*5**em,5**em+1)-F>0
            counts['total_gap']+=1; counts['discrete_e']+=1
            # Test the exact a bound for every a where the prefix is permissible.
            for a in (1,3,6,12):
                Fall=T*Q(2**a,2**a+1)
                if F>Fall:continue
                tail=Fall-F
                delta=G-tail
                assert delta==T/(2**a+1)>0 and 2**a<2/delta
                counts['uniform_a']+=1

# Actual two-source control data from three known solutions of the wider model.
controls=[(2,1,[],[3]),(6,1,[7,13],[3]),(18,4,[3,7,11,13,19,37,109],[79,157,313])]
for a,e,D2,D5 in controls:
    P=D2+D5; assert len(set(P))==len(P)
    edges={p:[q for q in P if split(p+1)[2]%q==0] for p in P}
    w=split(2**a+1)[1];X=w+sum(split(p+1)[1] for p in D2)
    Y=sum(split(p+1)[0] for p in D5)
    assert Y==fl2(5**X) and Y<=a and X<=e
    T=Q(5**X,2**Y)
    F2=prod((Q(p+1,p) for p in D2),start=Q(1));F5=prod((Q(p+1,p) for p in D5),start=Q(1))
    assert F2==T*Q(2**a,2**a+1) and F5==2/T*Q(5**e,5**e+1)
    for m in range(2,21):
        B=2**m;S,Rt,N,R,F,H,W=root_data(P,edges,B)
        U=tail_bound(B,len(Rt));eta=2-F-2*U
        assert eta<6/Q(5**X)
        counts['transfer_X']+=1
        S2,Rt2,N2,R2,F2p,H2,W2=root_data(D2,edges,B)
        U2=min(tail_bound(B,len(Rt2)),bounded_transfer_tail(B,len(Rt2),X-w-W2))
        G2=T-F2p
        assert G2==Q(5**X*R2-2**Y*N2,2**Y*R2)>0
        assert G2-2*U2<=T/(2**a+1)
        if G2-2*U2>0:assert 2**a<2/(G2-2*U2)
        counts['binary_gap']+=1

# Demonstration: a class with this exact lower prefix, ANY completion above B.
B=65536; m=16
edges={p:[q for q in P0 if split(p+1)[2]%q==0] for p in P0}
_,Rt,N,R,F,H,W=root_data(P0,edges,B)
assert sorted(Rt)==[13,37,109,313]
U=tail_bound(B,len(Rt));eta=2-F-2*U
old=Q(4*(m+1)**2+8,B)
assert eta>0 and 2-F-old<=0
# e>=41 is the actual H2 hypothesis. Use monotone exact target.
T41=Q(2*5**41,5**41+1);delta=T41-F-2*U
assert delta>0
A=fl2((2/delta).numerator//(2/delta).denominator)
Xcap=fl5((6/eta).numerator//(6/eta).denominator)
assert A==10 and Xcap==5
# Remove the artificial bound on frontier count at this fixed cutoff:
# every prefix component has a distinct actual leaf, of the form 2^h*5^t-1.
leaves=[]
for h in range(1,(B+1).bit_length()):
    for t in range(fl5(B+1)+1):
        p=2**h*5**t-1
        if 3<=p<=B and p!=5 and prime(p):leaves.append(p)
leaves.sort();assert len(leaves)==19
k=fl5(B+1);grid=Q(1,4*5**k)
for t in range(k+1):
    h=1
    while 2**h*5**t<=B+1:h+=1
    grid+=Q(2,2**h*5**t)
assert grid==Q(155473,1024000000)
uniform_tail=Q(4*len(leaves),B)+8*grid
assert uniform_tail==Q(607821,256000000)
threshold=T41-uniform_tail-Q(2,2**14)
broad_delta=T41-F-uniform_tail
broad_a=fl2((2/broad_delta).numerator//(2/broad_delta).denominator)
assert broad_a==11 and F<threshold
# A relaxed prefix that defeats automatic closure of the threshold condition.
# The added two vertices are disjoint smooth leaves, not source-root certificates.
relaxed=sorted(P0+[1249,1279]);assert prime(1249) and prime(1279)
assert split(1250)[2]==split(1280)[2]==1
relaxed_F=prod((Q(p+1,p) for p in relaxed),start=Q(1))
assert threshold<relaxed_F<2
broad={'leaves':leaves,'leaf_count':len(leaves),'grid':str(grid),'uniform_tail':str(uniform_tail),
       'threshold':str(threshold),'a_cap_if_F_le_F0':broad_a,
       'relaxed_prefix':relaxed,'relaxed_F':str(relaxed_F),
       'relaxed_scope':'local closure and unique supply only; exact source identities not imposed'}
result={'status':'PASS','counts':counts,'demonstration':{'B':B,'r':len(Rt),'R':R,'N':N,'F':str(F),'new_tail_bound_for_abundance':str(2*U),'old_K25_bound_for_abundance':str(old),'eta':str(eta),'delta_e_ge_41':str(delta),'a_cap':A,'X_cap':Xcap},'broad_cutoff':broad,'scope':'finite arithmetic regressions; universal proof in README; P0 is not an H2 solution; no Lean acceptance'}
(HERE/'verification.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps(result,indent=2,sort_keys=True))
