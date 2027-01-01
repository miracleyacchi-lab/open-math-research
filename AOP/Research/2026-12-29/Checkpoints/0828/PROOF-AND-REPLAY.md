# Nonlinear systematic mixed-alphabet codes: no subgroup divisibility, general role capacity

PAPER supplement to MixedAlphabetColoredDonors. Its signed tree repair and actual physical higher-order donor theorem are unchanged. The code construction, symmetric assignment and slot counting are replaced by the following systematic-code argument. In particular q_j need not divide any other physical dimension; even the maximum-alphabet injection condition can be relaxed by explicit finite fiber bounds. No finite-field rank arguments, no Lean/H3 changes.

## 1. Exact sufficient conditions on an arbitrary mixed Hamming product

Let first m≥2 physical factor alphabets be finite abelian groups B_i with size n_i≥2 and G=∏_(i≤m)B_i, τ=|G|. Let each subsequent alphabet A_j of size q_j≥2 be any finite abelian group (we will only need its cyclic labels for physical differences). No homomorphism of A_j into G is required. Instead assume functions f_j:A_j→G such that for each extra j:
* f_j is injective and every difference f_j(y)−f_j(x) for x≠y has Hamming support on at least TWO basis axes;
* the full nonzero difference sets Δ_j={f_j(y)−f_j(x):x≠y} and Δ_k for different extra axes j,k are disjoint.
All sets Δ_j are invariant by negation. The code is the actual systematic GRAPH
    h(y)=(−Σ_(j>m) f_j(y_j), y)
for every actual extra-coordinate tuple y, i.e. exactly one codeword in every physical basis box with fixed y. There are M=∏_(j>m)q_j=P/τ highs. This need not be a group or a linear code.

Distinct high words with extra tuples differing in only one position must differ in ≥2 basis positions by the first condition. Two distinct extra positions changed give a nonzero sum of two nonzero differences by the second condition and symmetry, so at least one basis position differs. With ≥3 extra positions already changed, Hamming separation is automatic. Thus min distance of highs is≥3. Consequently every ordinary word has at most ONE neighboring high at Hamming distance1.

Reserve designated physical mover axis m+1 and colored spares beyond it. As previously, choose ℓ with 2^ℓ≥m+1, m distinct nonzero u_i in (Z/2)^ℓ, and χ(S)=Σ_(i∈S)u_i. It suffices to reserve only one spare per actually used color on nonempty proper subsets of [m], Csp=|{χ(S):∅≠S⊊[m]}|≤2^ℓ. Assume s≥m+1+Csp, each spare alphabet has a fixed nonzero element η. For all singleton axes j choose any off-axis l(j)≠j and any map of their nonzero difference labels into nonzero offsets on l(j); let L_j^sing be its maximum fiber size. For each basis i choose any map of B_i's nonzero difference labels into nonzero offsets on m+1, with maximum fiber L_i^move. No injection is required. For cyclic alphabets the balanced offset maps can always attain
    L_j^sing=ceil((q_j−1)/(q_l(j)−1)),
    L_i^move=ceil((n_i−1)/(q_(m+1)−1))
by mapping label d (1..q_j−1 or 1..n_i−1) to 1+((d−1) mod (target_size−1)).
Put
    Bsing=Σ_j L_j^sing,
    Bmove=Σ_(i=1)^m L_i^move ∏_(h=i+1)^m n_h,
    Bdonor=∏_(i=1)^m(n_i+1)−τ−1,
    Bcap=Bsing+Bmove+Bdonor.
This is the general mixed-alphabet role bound.

The scalar theorem is precisely MixedAlphabetColoredDonors §1 with this Bcap and new code/label hypotheses: for ANY actual Segre core ambient N0, affine tangent D0 having genuine independent ordinary core tangents at r0,r0+1,r0+2, set
    P=∏q_j, H=Σ(q_j−1), M=P/τ,
    D=D0+H, g=N0−r0D, e=τg−D, ε=|e|, R=P r0+M.
If r0≥1, g≥2, g−1≥Mε, D>Mε, and
    r0≥Bcap g+(2^m−1)ε M²,
then BOTH true adjacent ordinary criticals (or the single perfect critical when e=0) and hence every ordinary rank have expected dimension. The preceding physical donor proof applies because we will verify all the needed flow/label hypotheses, not merely a fractional cover.

## 2. Symmetric exact target cardinality WITHOUT code translations

Put r0+1 owners at all highs h(y), r0 elsewhere. Each high has exactly H singleton low neighbors and no shared singleton neighbor (min3). Each low adjacent to a high is assigned to that unique high. Assign all other low words to the high in their own systematic box y. Write H_b=Σ_(i≤m)(n_i−1), H_x=Σ_(j>m)(q_j−1), so H=H_b+H_x.

A box y has τ−1 lows excluding h(y). Exactly H_b of these are its own basis singleton neighbors. Consider every extra tuple y' differing in one extra position. The word with basis coordinates of h(y') and extra coordinates y is a singleton neighbor of h(y') and lies in box y. Its basis differs from h(y) in ≥2 positions, so it is neither h(y) nor its own singleton. For different such y' these words are distinct: if h(y') and h(y'') had equal basis coordinates and y',y'' each one-step from y, those two distinct highs would have distance≤2, contradiction. Conversely any low of box y adjacent to a high outside its box arises exactly from such one-step y'. Thus precisely H_x of the τ−1 box lows are assigned OUT to other highs; and h(y) is assigned precisely H_x singleton lows IN from neighboring boxes, one for each possible extra coordinate change. Hence every high h(y) owns exactly τ−1 lows: H singleton targets and τ−1−H nonsingle targets. All nonsingle targets assigned to h(y) are in its own box and differ only in a subset J⊂[m] of size≥2. In particular H≤τ−1. This is a true integral symmetric assignment for any of the permitted nonlinear maps, even with arbitrary nonuniform q_j. It does NOT rely on equal singleton syndrome cosets or a group structure on the set of highs.

Therefore the actual central gaps are identical to the earlier signed coded construction: every high kernel dim d=D0−g, every singleton low conormal dim g−1, and every other low conormal dim g. Every high's baseline assigned demand is F=(τ−1)g−H=d+e. The total true r*=R+M e/D remains exact.

## 3. Actual owner role bounds without translations or injective offset maps

The same physical donor word patterns from the earlier theorem apply. For singleton target w+x e_j (cyclic coordinate difference x≠0), choose mover at w+offset(x)e_l(j); for nonsingle target at basis difference vector x supported on J, use mover at w+offset(x_i)e_(m+1) with i the first nonzero index, and each proper nonempty subset S donor at w+Σ_(j∈S)x_j e_j+η_χ(S)e_spare(χ(S)). Offsets are nonzero, so exactly the same Hamming distance separation, target invisibility and source privacy arguments hold as before (the actual pure labels are still distinct per selected flow). The color scheme gives distance≥3 between distinct duplicate members. Every moved singleton/nonsingle owner is adjacent to its own high and to no other (min3). The immobile donors have literal same core label, so higher-order corrections cancel every proper term using the actual column, not just spatial matching. These are the same actual physical motions and generic-core probe rank opens already proved.

It remains to bound each word's baseline owner load WITHOUT translating a linear code.

* Given any particular physical mover word, there is at most ONE adjacent high. This is true by min3; it applies to singleton and nonsingle movers even if l(j) is an extra axis. If such a high exists the actual changed coordinate offset is determined. For each original singleton direction j, at most L_j^sing different nonzero target differences give this mover. Thus the singleton role count is at most Bsing.
* For a nonsingle mover word with its unique adjacent high, the actual offset on m+1 is fixed. For every possible first nonzero basis index i, at most L_i^move first coefficients map to this offset, and later coordinates have ∏_(h>i)n_h possibilities. This gives at most Bmove choices. Not all such targets need be assigned to this high, but this is a valid upper bound.
* For a fixed actual donor word v and a particular proper nonempty subset S⊊[m], the spare axis and its offset η are fixed by the global color scheme. Subtract η from that coordinate of v to determine the SOURCE extra-coordinate pattern uniquely; its systematic high w is then uniquely identified. On the known basis axes of S, the donor word v determines the target's actual coordinate differences x_j. At most ∏_(i∉S)n_i target choices remain. Summing over S gives Bdonor. This proof works even when the spare axis label maps are nonlinear and some subsets share the same spare color.

Thus the baseline flow with g−1 or g units per assigned target has at most Bcap g actual distinct owner slots needed in each word. This is the precise replacement for earlier coset-translation counting. All extra tree units still need up to 2^m−1 slots each, by actual moved-axis count≤m.

## 4. Actual code tree and true signed transfer

Consider the usual Hamming graph on extra tuples y, connected since any extra label can be changed one axis at a time. The systematic highs inherit this graph. For an edge parent p=h(y), child h=h(y') where only extra coordinate j changes, p's singleton target v=(p_basis,y') is uniquely assigned to p, and h's singleton target v'=(h_basis,y) to h. From h to v the actual differences are solely basis-coordinate differences f_j(y'_j)−f_j(y_j) of support 2..m; likewise from p to v' the opposite differences. So every tree cross-transfer fits the established physical nonsingle donor motion on basis axes. This is exactly the required replacement for the earlier additive Cayley tree.

Now choose a spanning tree of these M highs, root u. As in the proved signed tree repair, for each nonroot vertex h with subtree count a_h assign f_h=ε a_h. All additional tree units sum≤ε M² and each target singleton needs at most Mε reassignment; capacity follows from g−1≥Mε. With e<0, upper R baseline fills every actual low; lower R−1 downgrades root and routes child subtree amounts into parent's singleton targets, replacing parent supplies where present. Each remaining high sends its exact entire d=F+ε kernel and no target overfills. With e>0, lower R removes ε baseline units from each high; upper R+1 upgrades root and routes subtree amounts from parents to child singleton targets replacing child old units, root demand F−H and root send F−H+(M−1)ε≤d+D0. All actual low targets filled. With e=0 baseline alone closes the perfect rank. The count identities use only min3 and symmetric target count, both established for the nonlinear code. The per-word slot margin above makes every correction role a distinct actual owner slot at population≥r0. Actual duplicate-class generic opens and literal higher-order donor minors therefore complete both rank signs. This proves the scalar theorem in §1.

## 5. Explicit indicator construction without divisibility

In particular take cyclic basis alphabets Z/n_i and arbitrary integer extra alphabets Z/q_j. Choose distinct supports I_j⊂[m] of size≥2, one for every extra axis. Assume only
    2≤q_j≤min_(i∈I_j)n_i.
For a label x chosen as its integer representative 0,...,q_j−1, define f_j(x)_i=x mod n_i on I_j and 0 elsewhere. Every nonzero difference y−x has absolute value between1 and q_j−1 < n_i, hence its support is exactly I_j, even when q_j does NOT divide ANY n_i. Thus distinct support difference sets are disjoint, injections hold, and the code satisfies §1. This graph is generally nonlinear with respect to the cyclic label groups because f_j is not a homomorphism under wraparound; no modular subgroup multiplication is used. This proves a strictly broader construction than MixedAlphabetColoredDonors §5.

The previous clean quantitative unconditional gate is retained if m≥4, n_i≥4m, N=max n_i occurs at least twice, choose q_(m+1)=N and I_(m+1) on max basis axes, and choose s between m+1+2^ceil(log2(m+1)) and 2^m−1. Then q_j≤N guarantees all needed nonzero mover injections (two max axes available for singleton off-axis), so Bsing=s, Bmove and Bdonor are unchanged and Bcap≤τ/2 by the previous ratio proof. Both already proved explicit core constructions apply UNCHANGED: the elementary signed/perfect skew core using the actual τ,H,P,M and z; and the strict balanced low-aspect signed core using only CP0284 lower plus its exact count gates. Those proofs used only these integers and Bcap≤τ/2, not the subgroup code. Thus all-rank genuine infinite families now permit heterogeneous nondivisor physical factors even when the basis sizes themselves vary; choose each q_j anywhere in its allowed interval, independently. A desired finite list of arbitrary integer dimensions is embedded simply by choosing N≥max(4m,max desired sizes), no longer requiring N to be any common multiple. The exact minimum dimension can again be any prescribed integer. This is not closure for arbitrary preassigned full formats: sufficient supports/spares/own-core gate and actual slot margin remain essential. The more general difference-set and noninjective fiber gates in §§1–4 may be used outside the simple indicator/large-basis corollary.

## 6. Replay and scope

The new finite label replay verifies a nondivisor nonlinear SYSTEMATIC code on heterogeneous cyclic alphabets, exact symmetric assignment counts, actual mover and donor role bounds even with NONINJECTIVE offset maps, and all pairwise duplicate separation and target invisibility for each role class. It is a check of the new label combinatorics, not a proof by sample or a tensor rank computation. The theorem above proves the full gates symbolically. The separate exact large-parameter replay tests heterogeneous nondivisor families for both signs and perfect, with the explicit new bound and no codeword/rank computations from older work.

```python
#!/usr/bin/env python3
"""New nonlinear code label replay, plus mixed nondivisor exact arithmetic."""
from itertools import product,combinations
from collections import Counter,defaultdict
from math import prod
from fractions import Fraction
# New tiny label-only structural check, no tangent ranks.
m=3;ns=[3,4,5];qs=ns+[3,3,4,2];s=len(qs)
supports=[(0,1),(0,2),(1,2),(0,1,2)]
assert any(ns[i]%q for q,J in zip(qs[m:],supports) for i in J)
def high(y):
    return tuple(-sum(v for v,J in zip(y,supports) if i in J)%ns[i] for i in range(m))+tuple(y)
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
def add(w,updates):
    z=list(w)
    for j,d in updates.items():z[j]=(z[j]+d)%qs[j]
    return tuple(z)
Y=list(product(*[range(q) for q in qs[m:]]))
C={high(y) for y in Y};assert len(C)==len(Y)
assert all(hd(a,b)>=3 for a,b in combinations(C,2))
W=list(product(*[range(q) for q in qs]));H=sum(q-1 for q in qs)
assign={}
for w in C:
    for j,q in enumerate(qs):
        for x in range(1,q):
            v=add(w,{j:x});assert v not in C and v not in assign
            assign[v]=w
for v in W:
    if v not in C and v not in assign:assign[v]=high(v[m:])
assert len(assign)==len(W)-len(C)
allct=Counter(assign.values())
singct=Counter(w for v,w in assign.items() if hd(v,w)==1)
assert all(allct[w]==prod(ns)-1 and singct[w]==H for w in C)
for p,h in combinations(C,2):
    if hd(p[m:],h[m:])!=1:continue
    v=p[:m]+h[m:];vp=h[:m]+p[m:]
    assert assign[v]==p and assign[vp]==h
    assert 2<=hd(h,v)<=m and 2<=hd(p,vp)<=m
ls=[(j+1)%s for j in range(s)]
def offset(x,j):return 1+(x-1)%(qs[j]-1)
us=[1,2,3]
def color(S):
    c=0
    for i in S:c^=us[i]
    return c
colors=sorted({color(S) for k in range(1,m) for S in combinations(range(m),k)})
spare={c:m+1+i for i,c in enumerate(colors)}
assert len(colors)==3 and max(spare.values())<s
ct=Counter();class_count=0
for v,w in assign.items():
    J=[i for i in range(s) if v[i]!=w[i]]
    x={i:(v[i]-w[i])%qs[i] for i in J}
    if len(J)==1:
        j=J[0];u=add(w,{ls[j]:offset(x[j],ls[j])})
        members=[u]
    else:
        assert max(J)<m
        i=J[0];u=add(w,{m:offset(x[i],m)})
        members=[u]
        for k in range(1,len(J)):
            for S in combinations(J,k):
                changes={i:x[i] for i in S};changes[spare[color(S)]]=1
                members.append(add(w,changes))
    assert hd(w,u)==1 and all(hd(h,u)>=2 for h in C if h!=w)
    assert all(hd(a,b)>=3 for a,b in combinations(members,2))
    assert all(hd(a,v)>=2 for a in members)
    ct.update(members);class_count+=1
Lsing=[(qs[j]-2)//(qs[ls[j]]-1)+1 for j in range(s)]
Lmove=[(ns[i]-2)//(qs[m]-1)+1 for i in range(m)]
Bsing=sum(Lsing);Bmove=sum(Lmove[i]*prod(ns[i+1:]) for i in range(m))
Bdon=prod(n+1 for n in ns)-prod(ns)-1;Bcap=Bsing+Bmove+Bdon
assert max(Lsing+Lmove)>1 and max(ct.values())<=Bcap
print("PASS nonlinear label graph:",len(W),"words",len(C),"highs",class_count,"classes, max unit load",max(ct.values()),"bound",Bcap)
# New nondivisor large-profile arithmetic without enumerating its codewords.
cases=0
for m in range(4,9):
    N=4*m*100+17;ns=[N,N]+[N-i for i in range(2,m)]
    tau=prod(ns)
    supports=[tuple(i for i in range(m) if mask>>i&1)
              for mask in range(1<<m) if mask.bit_count()>=2]
    assert supports[0]==(0,1) and min(ns)>=4*m
    for s in [m+1+(1<<m.bit_length()),2**m-1]:
        I=supports[:s-m]
        qs=ns+[N]+[3+i%11 for i in range(s-m-1)]
        assert all(q<=min(ns[i] for i in J) for q,J in zip(qs[m:],I))
        assert any(ns[i]%q for q,J in zip(qs[m:],I) for i in J)
        H=sum(q-1 for q in qs);P=prod(qs);M=P//tau
        Bcap=s+sum(prod(ns[i+1:]) for i in range(m))+prod(n+1 for n in ns)-tau-1
        assert H<tau and 2*Bcap<=tau and P==M*tau
        for e in [-7,-1,0,1,7]:
            eps=abs(e);z=M*eps+2
            a=tau*z+1;b=tau*tau*z*z+tau*z*(H-1)-z-e
            L=a+b-2;E=L+H;r0=a*b-E;c=r0+z;D0=L+c;D=D0+H
            N0=a*b*c;g=N0-r0*D
            assert r0>0 and r0+2<=min(c,a*b-L)
            assert tau*g-D==e and g>=2 and g-1>=M*eps and D>M*eps
            assert r0>=Bcap*g+(2**m-1)*eps*M*M
            R=P*r0+M;star=Fraction(P*N0,D)
            assert star==R+Fraction(M*e,D)
            if e<0:assert R-1<star<R
            elif e>0:assert R<star<R+1
            else:assert R==star
            cases+=1
print(f"PASS: {cases} nondivisor signed/perfect large-profile arithmetic cases; no old code/replay or tensor check")
```

```
31754a1c0e68b18aa7efbbf3777fc4d16beb41a5a2d9cb8a9c710d588bdacded  -
PASS nonlinear label graph: 4320 words 72 highs 4248 classes, max unit load 39 bound 101
PASS: 50 nondivisor signed/perfect large-profile arithmetic cases; no old code/replay or tensor check
```
