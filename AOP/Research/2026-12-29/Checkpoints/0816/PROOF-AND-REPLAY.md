# Arbitrary higher-order nonperfect coded endpoints via a tree of physical donor relays

PAPER extension of the independently checked GenericCoreDonorLower input, HigherWordDonorTransfer true higher-order mechanism, and q-ary coded perfect construction. This theorem no longer requires perfect density equality: any prescribed nonzero signed integer mismatch e is realized, both adjacent ordinary criticals are proved, and arbitrary movement order m≥2 is accommodated. Finite-field codes are used ONLY to index actual physical basis labels and translate combinatorial word patterns. All actual tangent ranks, pure marks, conormals and rank-open arguments are in characteristic zero over C. No Lean/H3 changes. No assertion all formats satisfy these gates.

## 1. Exact parameters, elementary core, and signed critical endpoints
Choose any integer m≥2 and any prime power Q≥4m. Put τ=Q^m. Choose an integer number s of true extra factors satisfying
    m+2^m−1 ≤ s ≤ (Q^m−1)/(Q−1).
(All these extra factors have physical vector dimension Q.) The stated lower bound reserves m basis axes, one off-axis mover coordinate, and one distinct donor-spare coordinate for every nonempty proper subset of [m]. Let H=s(Q−1), P=Q^s, M=P/τ=Q^(s−m). Choose any nonzero signed integer e, ε=|e|, and an integer z≥Mε+2. Define three true core dimensions and two counts
    a=τz+1,
    b=τ² z²+τ z(H−1)−z−e,
    L=a+b−2, E=L+H,
    r0=ab−E, c=r0+z.
The full actual format is (a,b,c,Q,...,Q) with s original Q factors. Core ambient N0=ab c, affine tangent dim D0=L+c. Global D=D0+H, define g0=Ez. All a,b,c are positive dims ≥2 and r0≥1 by the large explicit z above. Direct multiplication gives
    ab=z(τE−1)−e,
    N0−r0D = E z =g0,
    D=E+r0+z=ab+z=τ g0−e.
Thus τ N0−(τr0+1)D=e, a genuine signed density mismatch. Put R=P r0+M. Full ambient is P N0, and
    r*=P N0/D=R+M e/D.
Our explicit gate implies E≥τ z, g0−1≥Mε and D=τg0−e>Mε. (Indeed b≥τ² z²−2z for z≥ε, hence E≥τz; with z≥Mε+2 all inequalities strict.) Consequently the critical is genuinely nonintegral: if e<0 then R−1<r*<R, if e>0 then R<r*<R+1. The paper below proves BOTH actual adjacent ordinary ranks for either sign.

All needed core owner counts r0,r0+1,r0+2 give true independent actual ordinary tangents: E=L+H≥L+2 implies r0+2≤ab−L and z≥2 implies r0+2≤c. Use the elementary true three-factor C-coordinate argument of GenericCoreDonorLower/QaryCodedSecondOrder: p independent actual marks up to min(c,ab−L) have affine tangent rank p(L+c), by choosing independent C-coordinate owners and in each occupied C slice the AB tangent plus other p−1 pure AB radial additions as an independent actual quotient span. Thus the generic independent-core probe theorem applies at every word. There is no assumed earlier generic-rank classification.

## 2. Code leader patterns and slot budgets (exact for ANY m)
In the m-dimensional label syndrome space 𝔽_Q^m choose s pairwise nonproportional nonzero columns h_1,...,h_s with h_1,...,h_m the standard basis. This is possible by the displayed upper s bound. Index the s selected extra coordinate bases by 𝔽_Q. Define code C={w: Σ_j w_j h_j=0}; full row rank m, size M; every nonzero codeword has Hamming weight at least3. For each nonzero syndrome choose its unique weight-one leader α e_j if it is singleton syndrome α h_j (there are H=s(Q−1) such), else choose the canonical leader Σ_(j∈J) x_j e_j supported on the nonzero coordinates J⊂[m] of its syndrome x=(x_1,...,x_m); size |J|≥2. Thus each low word has exactly one baseline assigned high (subtract leader); code min3 gives singleton lows exactly one actual neighboring high.

For baseline owner pattern put r0+1 at every code high, r0 elsewhere, totaling R. Central true gap values from the generic core lemma are:
    high: G= g0−D0,   kernel dim d=D0−g0;
    singleton low: G=g0−1;
    nonsingle low: G=g0.
Each high's assigned baseline low demand is
    F=H(g0−1)+(τ−1−H)g0=(τ−1)g0−H.
Since D=τg0−e, its true surplus kernel d=F−e. This equation holds without perfect density; it is the mismatch the tree routing repairs.

For any flow unit assigned along a singleton physical coordinate change α e_j from high w, choose source mover word w+α e_(j+1) (cyclic over all s axes), no donor. This is a true incoming off-axis neighbor and distant to target. For any nonsingle leader support J⊂[m] of size ≥2 with coordinates x_j, choose mover at w+α e_(m+1), α the first nonzero x_j in index order. For each nonempty proper S⊂J, choose donor word w+Σ_(j∈S)x_j e_j + e_(j_S), with j_S a globally fixed distinct spare axis for every nonempty proper subset of [m], from the reserved 2^m−2 axes beyond m+1. Here spare coordinate value is field1, nonzero. The donor/copy classes obey exact higher-order separation: source-mover word and any donor differ in |S|+2≥3 axes; two donor words differ in at least one basis-axis and both distinct spare axes, distance≥3; donor vs final target differs in |J\S|+1≥2 axes, mover vs target differs in |J|+1. Source privacy relative to all OTHER code highs is automatic because mover is distance1 from own code high and code min distance3. The previous true HigherWordDonorTransfer now supplies the exact order-|J| combination via immobile literal donor replacement columns, after enforcing separated equal-core-label classes. All source and donor slots chosen distinct. These same patterns apply to ANY target accessible by a weight≥2 vector supported in [m], not just the baseline assigned leader.

For the baseline flow all highs send exactly F units to their own originally assigned low targets (one per each syndrome, multiplicity g0−1 for singleton or g0 otherwise). This is the reference slot budget before correcting signed mismatch, not assumed feasible as completed rank when e≠0. Code translation of each role offset traverses its syndrome coset exactly once, so each word receives:
* at most g0−1 singleton-mover labels (cyclic axis assignment permutes singleton syndromes);
* at most g0 (Q^m−1)/(Q−1) nonsingle mover labels: fixing a mover syndrome fixes its first nonzero coordinate value α (or gives zero contributions); the number of full syndrome vectors whose first nonzero value equals that α is Σ_(j=1)^m Q^(m−j)=(Q^m−1)/(Q−1);
* at most g0 Σ_(j=1)^(m−1) choose(m,j)Q^(m−j) donor labels: for fixed subset S, its offset syndrome Σ_(j∈S)x_j h_j +h_(j_S) determines ALL those x_j (basis columns independent), hence each donor coset gets contributions from at most Q^(m−|S|) target syndromes. Sum over proper nonempty S⊂[m].
Thus baseline owner slot load at any word is bounded by
    Bcap g0−1,  Bcap=(Q+1)^m−Q^m+(Q^m−1)/(Q−1).
All first- and higher-order roles counted and physical donor words explicitly assigned by their offsets.

We have explicit ROOM for tree-routing corrections. Using binom(m,j)≤m^j and Q≥4m and Q≥8, 
    Bcap/τ ≤ ((1−m/Q)^−1−1)+1/(Q−1) ≤ 1/3+1/7 =10/21.
Moreover r0=(τz−1)E−z−e, hence
    r0−Bcap g0 = ((τ−Bcap)z−1)E−z−e
                ≥ τ² z²/3−2z
                ≥ (2^m−1) z²
                ≥ (2^m−1) ε M².
The first estimate uses E≥τz, z≥ε+1, τ≥8^m and (τ−Bcap)z−1≥τz/3. The second follows since τ≥8^m yields τ²/3−2≥2^m−1 (m≥2). The third uses z≥Mε. All bounds are explicit integers/real inequalities valid universally in this family. Even after adding up to ε M² new flow units with up to 2^m−1 owner slots per unit (its actual mover plus all proper-subset donors), every word's total demanded distinct slots fits its actual r_w population ≥r0. Thus disjoint duplicate classes and actual mover assignments can be made by plain per-word slot counting. This allows the tree corrections below without a finite covering or owner assignment search.

## 3. Code tree and actual neighboring transfer targets
Write h_j=(α_(j,1),...,α_(j,m)) for each j>m. The actual label-code generators
    g_j=e_j−Σ_(i=1)^m α_(j,i)e_i
span C over 𝔽_Q. Each has weight at least3 since the column h_j is nonproportional to all basis columns, so at least two α_(j,i) nonzero; weight≤m+1. The graph on code highs joining w to w+λ g_j for every λ≠0 is connected (each code element is a sum of scalar multiples of these generators). Choose any spanning tree rooted at one code word u0. Tree orientation is parent-to-child; for an edge parent p and child h=p+λg_j use the following true accessible low targets:
    target originally assigned to parent p: v=p+λ e_j,
    target originally assigned to child h: v'=h−λ e_j.
Each is a singleton syndrome low uniquely assigned to that stated high. The first differs from child h by λ Σ_i α_(j,i) e_i; the second differs from parent p by −λ Σ_i α_(j,i)e_i. Thus each cross-edge reassignment is an actual transfer with 2..m moved physical axes all in [m], to which the genuine higher-order donor offset construction of §2 directly applies. Exact source privacy and duplicate-class distance/target invisibility persist. There is no artificial linear combination of separate physical donor labels; all lower-order terms canceled by the same-core literal replacements.

For each nonroot high h let n_h be its subtree size, f_h=ε n_h. The total sum of f_h over tree edges is ≤ε M², since each ≤ε M and there are M−1. At any high, sum of child f's is f_h−ε if nonroot. At the root it is (M−1)ε. At any particular low target, all reassignment amounts involving it sum to at most ε M (indeed all such target amounts arise at its unique assigned parent's/child's incident edges in the chosen direction; even if several children use the same singleton low the sum is ≤ε total subtree size). In fact children with differing λ,j give different singleton target labels, but this sharper distinction is unnecessary. Since g0−1≥Mε, every necessary reduction of baseline assigned units and every insertion into a free root target fits exactly. These are integer flows. All additional rerouted units use at most the counted ε M² actual high-order role families; subtracting old units only frees slots. The slot bound of §2 and per-word independent owner label allocation thus applies to the final corrected flows.

## 4. Negative mismatch e=−ε: upper R, lower R−1
At the true upper R, use the baseline code counts (r0+1 at every codeword, r0 elsewhere). Each high kernel dim d=F+ε from §2 exceeds its assigned target demand F by ε. Send its actual F baseline units; all lows filled exactly. Generic core-probe theorem, true duplicate classes and higher-order exact corrections apply as proved. This yields genuine full rank at R.

For the true lower R−1, downgrade ONLY root u0 from r0+1 to r0. Root is now a low word, with gap g0. All other highs' actual dimensions unchanged because no other code high is its neighbor. Former singleton lows assigned to root gain one additional unit of gap (root no longer high neighbor), so have g0 rather than g0−1; its other targets remain g0. For every remaining high, every one of its original assigned low targets retains the exact baseline demand: a singleton assigned to it cannot also neighbor the old root (code min3), and a nonsingle low neighbors no code highs. Thus each remaining high kernel still has F+ε and its own old target demand is still F.

Start with the old baseline assignments of all remaining highs (root sends none). For each edge parent p and child h, send f_h units FROM child h TO the parent's singleton target v=p+λe_j of §3. If p≠root, remove that same number f_h from p's old assigned flow to this target. If p=root its former target is free, there was no assigned root flow; the insertion fits its now g0 capacity. At every nonroot high the actual final outgoing count equals
    F−Σ_children f_child+f_h=F+ε=d,
so ALL its true kernel directions have a target. All low arrivals fit their actual gap: at a nonroot parent's target exactly the same count has been replaced, and root's former targets merely receive from their free capacity. Root itself remains unused in this transfer. Source highs still a subset of the code (privacy retained). All assigned source→target distances are ≤m (tree reassignments are basis-supported weight between2 and m); slot/copy separation and probe rank conditions therefore hold via §§2–3 and the established HigherWordDonorTransfer theorem. The actual lower tangent relation kernel is completely repaired, giving independent r_- full tangents. This proof explicitly consumes all high directions; it does not treat a nonperfect expected sign as a same-sign central certificate.

## 5. Positive mismatch e=+ε: lower R, upper R+1
At the true lower R use baseline code counts. Each high kernel dim d=F−ε (positive since g0−1≥Mε), so reduce its assigned old flow by ε from any one of its singleton targets (capacity g0−1≥ε). These actual source sends equal all its kernel directions and every target arrival remains within its demand. The same true higher-order construction gives independent lower rank at R.

For true upper R+1, UPGRADE ONLY root from r0+1 to r0+2 (core independence at this count was established in §1). Its true kernel increases by D0 since its incoming owner count stays fixed; every other high unchanged (code min3), all its singleton adjacent lows now have gap g0−2 (instead of g0−1), all its nonsingle targets unchanged. Every other originally assigned low retains its old demand F distribution by the same neighbor uniqueness argument. Thus root's own assigned total demand is F−H, its true kernel is F−ε+D0; every other high has true kernel F−ε vs its old demand F.

Take baseline assignments with root singleton demands decreased by1 each. Reverse the tree correction: for each parent p and child h, send f_h units FROM parent p TO the child's singleton target v'=h−λ e_j of §3. Remove those same f_h from child's original assignment to this target (fits g0−1). All these target arrivals are exact replacements; no unfilled new target arises. The final nonroot high's actual outgoing is
    F−f_h+Σ_children f_child=F−ε=d,
its true capacity. Root sends its adjusted baseline plus child flows, namely
    F−H+(M−1)ε ≤ F−ε+D0,
since D0+H=D>Mε. Thus its true capacity suffices. Every actual low target receives its full correct demand including all root singleton decreases, and no other low word changes. Code high set remains the same, all source privacy holds. Use the exact actual higher-order donor proof for every flow unit. The entire actual low conormal is repaired, filling the true ambient at R+1. The unused root surplus accounts for the global expected excess, not a missing rank.

## 6. Final scope
Both signs of any prescribed nonzero integer mismatch e are thus treated, for every admissible prime power Q, arbitrarily selected legal m,s and explicit z bound. Deleting from the actual independent lower tuple and adding to the actual spanning upper tuple gives all ordinary ranks. The core a,b,c and original factor widths grow with Q,z; arbitrary minimum dimension and arbitrarily large actual factor count follow by choosing Q and s sufficiently large. If a genuinely mth-order baseline leader is desired choose s below the projective-direction maximum and omit an all-nonzero standard-coordinate line; the syndrome with that vector has no singleton representation and requires its mth-order canonical leader. Even when a chosen baseline has only smaller leaders, tree reassignments use actual weight 2..m moves. No uniform arbitrary-format or arbitrary-density AOP theorem is asserted, and all earlier perfect/off-density/finite-shape proofs remain separate. All actual ranks here follow from elementary core independence and the true higher-order donor/probe theorem, not from computation or prior AOP classification.

## Exact signed parameter/slot-bound replay
Python 3 exit 0; checks signed integer formulas, explicit inequalities, perfect-offset critical rounding, core gate, and available slot slack for m=2..8 and both signs. Not a codeword enumeration or tensor rank computation. Script SHA256 90a752d461dbaea822080ebd911c62e935c9b677b8deb9de7db976154726ea08.

```python
#!/usr/bin/env python3
"""Exact gate arithmetic for the arbitrary-order signed coded bridge.
No codeword enumeration, finite-field tangent calculation, or earlier rank replay.
"""
from fractions import Fraction
from math import isqrt
def prime_above(n):
    q=n+1
    while any(q%d==0 for d in range(2,isqrt(q)+1)):q+=1
    return q
cases=0
for m in range(2,9):
  Q=prime_above(4*m)
  t=Q**m
  for s in [m+2**m-1, min((t-1)//(Q-1),m+2**m+10)]:
    assert s<=(t-1)//(Q-1)
    H=s*(Q-1);P=Q**s;M=P//t
    Bcap=(Q+1)**m-t+(t-1)//(Q-1)
    assert Fraction(Bcap,t)<=Fraction(10,21)
    for e in [-15,-1,1,15]:
      eps=abs(e);z=M*eps+2
      a=t*z+1;b=t*t*z*z+t*z*(H-1)-z-e
      L=a+b-2;E=L+H;r0=a*b-E;c=r0+z
      D0=L+c;D=D0+H;N0=a*b*c;g0=E*z
      assert r0>0 and r0+2<=min(c,a*b-L)
      assert D==t*g0-e and t*N0-(t*r0+1)*D==e
      assert g0-1>=M*eps and D>M*eps
      assert r0>=Bcap*g0-1+(2**m-1)*eps*M*M
      R=P*r0+M;star=Fraction(P*N0,D)
      assert star==R+Fraction(M*e,D) and star.denominator!=1
      F=(t-1)*g0-H;d=F-e
      assert d==D0-g0 and d>0
      if e<0:
        assert d==F+eps and R-1<star<R
        assert (M-1)*d>0 # root removed, tree flow uses d at each remaining high
      else:
        assert d==F-eps and R<star<R+1
        assert (F-H)+(M-1)*eps<=d+D0
      cases+=1
print(f"PASS: {cases} signed prime-alphabet exact parameter families (m=2..8), no tensor or codeword enumeration")
```

```
90a752d461dbaea822080ebd911c62e935c9b677b8deb9de7db976154726ea08  -
PASS: 56 signed prime-alphabet exact parameter families (m=2..8), no tensor or codeword enumeration
```
