# Arbitrary h genuine one-core multiple-owner rows (up to h−1), coordinate class blocks and exact balanced actual degeneration

2027-01-01 JST. Generalizes true doubled-row theorem to MULTIPLE owners per row, can prove ordinary perfect arbitrary denominator shapes with T>2A. Both quota parity types under explicit integral class-block and Hall gates. Purely symbolic, no fixed h iteration or finite rank scan. Independent mathematical review requested. No arbitrary AOP or Lean completeness claim.

## 1. Exact local theorem and class-block conditions

Format (h,M,N), h>=5, M<=N, M<t<=N, t ordinary true tangent labels, u arbitrary actual first-axis pure-core radial aux (other counts zero). No assumption t<2M. Put d=t−M>0,t=h n+r,1<=r<h,n>=4h+10,l=h−r. HIGH coordinate classes r with n+1 labels each; LOW l with n each. Partition SOME of the h coordinate classes into disjoint blocks G of size p_G in {2,...,h−1}, each block contains only SAME type (all high or all low). Remaining classes ungrouped (singleton forbidden block). Choose a fully ungrouped designated coordinate g0. For each G fix integer c_G between0 and n_G (common class size), with
  Σ_G (p_G−1)c_G = d.
This is exact physical row count condition, not fractional and no implicit all d. Within each G construct c_G distinct physical M rows, one owner from EACH class in G, consuming c_G labels per class. All other labels standalone singleton rows; at least one genuine designated singleton label in ungrouped g0. Thus t labels, exact M rows, multiplicity of each multirole row p_G≤h−1. N≥t allows distinct ordinary cols.

Within each type, require forbidden block sizes (including ungrouped singletons) at most HALF size of that type if both r,l>=2. In singleton-type case:
- r=1: choose special LOW L1 fully ungrouped, all grouped low classes among remaining l−1 normal lows, and every block there at most half that normal set size;
- l=1: choose special HIGH H1 fully ungrouped, analogous remaining r−1 normals.
These exact block-size gates ensure legal derangements retaining weights outside own block. 
Put L=M+N−2. Assume EITHER
 (EVEN) L=2h f, f=n+δ, δ∈{0,1,2}; or
 (ODD) L=h(2f+1), f=n+δ, δ∈{0,1,2}, with extra special-pair Hall gate:
    let mhalf = half number of half-quota classes (LOW if r odd, HIGH if l odd); pmax=max(1,max_G p_G).
    require mhalf>=2 pmax OR every half-quota class entirely ungrouped.
Then true generic affine rank min(hMN,t(h+M+N−2)+hu). These are sufficient physical packing conditions, not arbitrary middle theorem. t>N with simultaneous multiple cores, unknown quotient/small n, absent block capacity or parity Hall not asserted by this proof.

## 2. Actual multiple-owner row augmentation: p(p−1) independent genuine rows

For each actual multi-owner row r with p owners x_1..x_p (p<=h−1), choose their M factor marks y_i=e_r+η τ_i e_0 for p distinct scalars τ_i (one may0); e_0 designated singleton row. Every ordinary N mark z_i is its own distinct basis col. Singletons y basis unchanged. First-axis actual x freely varying, any h distinct independent generically. At η≠0 actual conormal H satisfies own A-arm H(y_i,z_i)=0 and all other owner k's C-arm x_k^T H(y_k,z)=0 for every z. At z=z_i subtract own zero evaluated by x_k:
 x_k^T H(y_k−y_i,z_i)=η(τ_k−τ_i) x_k^T H(e_0,z_i)=0.
Thus for EVERY ordered distinct owner i,k in same multirow the actual extra scalar equation x_k^T H(e_0,z_i)=0 is genuine consequence. Append all such rows (constant in η here), then specialize augmented polynomial system η0. This generalizes exactly two-owner CP0935 derivation, no independent arbitrary row supply.

At η0, ordinary conormal cells: row r degree P=#owners p_r<=h−1, head col j degree1 (free degree0). Nonowned cell annihilates all P row-owner x plus head-col x if any, distinct actual labels except owned; dimension h−P−1 (head) or h−P free. Owned cell zero. First designation0 singleton unrelated to all multi owners. Row0×owned head col i of a p-row has base dimension h−2 (annihilate x0,x_i); p−1 additional rows from every other owner k in that SAME physical row reduce it to h−p−1 because x0 plus p distinct owners all independent (p+1<=h). Distinct physical cols for all ordinary labels, every extra row lives on its own single row0 cell; hence exactly p−1 independent new equations per each of p owner cols, no duplicate. No other cells touched by these added constraints.
Before augmentation total conormal dimension is
 hMN−t(M+N)−Σ_owned(h−P−1)
 = hMN−t(M+N+h−2)+Σ_rows P(P−1).
Indeed degree-sum t on both core axes, subtract owned cells' would-be dimension h−P−1. Extra count exactly Σ_rows P(P−1) by preceding independent row0 derivation. Therefore augmented raw conormal D=hMN−t(M+N+h−2), independent literal cells. This proves exact chart independent of later packing/coordinate assignment, including arbitrary p<=h−1. A nonzero minor on augmented system persists to actual η≠0 where added equations true consequences.

## 3. Second hierarchical x degeneration, exact base support cancellation for MULTI-owner rows

Now on **η=0 first-augmented chart**, actual x owner labels grouped by their assigned coordinate classes as §1. For each label i local order in class g choose actual
 x_{g,i}(ε)=e_g+ε^i v_{g,i}
 with direction v supported outside the ENTIRE forbidden class block containing g (outside {g} if ungrouped). Each physical multi-owner row comprises one distinct class from its whole block G; designated row0 class g0 wholly ungrouped. All labels of a given class occupy different physical M rows, distinct N cols.
For a pair of SAME-class labels i<j, in both ordered head cells (row of i,col of j) and transpose (row of j,col of i), ordinary augmented chart has annihilation by both actual x labels (one from row-owner set, one col owner). At ε≠0 their difference/ε^i gives extra genuine polynomial row v_i−ε^(j−i)v_j. Append these only true chart consequences, specialize ε0. The other owner classes in a multirow of class g are exactly OTHER members of its block G, and v_i outside G. Thus new row independent of already excluded coordinate directions in either ordered cell, whether row belongs to singleton or whole block. No class repeated inside own multirow. For cross different classes, if col class matches some row owner, it is precisely one same-class pair accounted, otherwise ordinary exclusions distinct. Row0 augmented extra cells contain g0 plus all classes of a multirow block, distinct, so no further repeated label there. At ε0 chart cells retain exact raw dimensions, independent except special parity couplings addressed below. All before-mix base coordinate support counts exact.

For scalar component k, n_k class labels occupy n_k DISTINCT rows (one per actual class in each multirow) and n_k head cols. After coordinate row/col exclusions remaining ((M-n_k)(N-n_k)) scalar cell positions. Define d_k=Σ_{multirows containing class k}(P−1), number of OTHER owner labels of those physical rows. Own center cells of class k (n_k) and own cells of all those d_k other labels already excluded by class-k row/col removals; all distinct since each owner appears once. Remaining t−n_k−d_k own center cells killed, leaving
 (M−n_k)(N−n_k)−(t−n_k)+d_k.
The FIRST augmentation row0 constraints remove exactly d_k of these:
 if k=g0, no multi-owner class g0, d_k=0, row0 already excluded;
 if k≠g0, row0 not excluded, for each multirow containing k its p−1 OTHER owner cols do not exclude k originally (col constraint is other class, row0 g0), but derived x_k on row0 in exactly those cols removes component k. Its own class-k col already excluded; no further extra loss. Distinct cols across ordinary labels, no duplicate.
Hence exact base after cancellation
 F(n_k)=(M−n_k)(N−n_k)−(t−n_k)
 IDENTICAL to independent-owner formula, for all actual multiplicities allowed. This is why class-block grouping matters.

Same-class unordered label pair augmentation at ε0 removes the v_i-direction in both ordered head cells; no other class of same physical row contains its support since v_i outside G. For an ordinary coordinate direction target k this removes 2(n_g−i) distinct scalar coordinate positions over all later labels. For a special parity weight1 item it gives one true coupling row per of two opposed cells. No cell owned because same-class labels occupy distinct physical rows and cols; if row0 is among pair, its unmatched g0 class labels singleton and no row0 double-label special added constraints there. All these exact omission counts not a heuristic.

## 4. Exact integral quota assignment with forbidden class BLOCK

Desired uniform scalar support U=D/h (integer since L divisible h) needs omissions weight
 (F(n_k)−U)/2 = n_k(n_k−1)/2 + (t/h−n_k)L/2.
Source class g list of indivisible weights 1..n_g−1, each earlier i weight n_g−i controls all later same-class unordered pairs. Forbidden targets entire class block G (including source), singleton block if ungrouped, because target direction must avoid all other physical multirow owner classes. 
All prior EVEN large-quotient proof quotas and ODD rounded quotas are exactly these formulas (same n,r,L). Their within-source disjoint pair allocations unchanged. Only destination legality requires verification:
- cross-type transfers HIGH→LOW and singleton swaps cross-type always legal because blocks only SAME type.
- need derangement of groups within each type, or within normal set after singleton swap, avoiding entire block. On set of K labels partitioned into forbidden blocks with max block <=K/2, bipartite matching to K targets with same forbid: if subset of sources within one block B, neighborhood all other blocks size K−|B|>=|B|>=subset; if subset intersects ≥2 blocks, union all targets since blocks disjoint. Hall gives exact permutation avoiding entire source block. If only singleton blocks, ordinary derangement. Designated swap label ungrouped by hypothesis (single-type cases).

Thus **EVEN** quota allocation of f99e977… §3 valid: each high sends one disjoint pair sum f to every low target, retains rest legal same-type derangement; lows send all via legal derangement. Singleton-type swaps and δ redirect remain legal (swap labels ungrouped, other targets different type or legal normal perm; redirect to unmatched special low or different-type high). No changed arithmetic, exact target quotas T_L+r f / T_H−l f. Every destination outside entire block.

For **ODD**, apply acad051… §3 rounded quota assignments with checkerboard high→low sums f or f+1, legal same-type block-avoiding derangements, same singleton swaps/redirects (ungrouped swap labels and different types) and same disjoint pair supply with reserved weight1. This gives integer quotas exact and half targets rounded floor/ceil, equal OVER/UNDER counts mhalf. Each over target's supplying source distinct, assigned target already legal. A special weight1 removed from over source must target BOTH over and one under coordinate outside source's entire block. With max block size pmax, each over forbids at most pmax under labels; each under forbidden by at most pmax over sources (all sources in that same forbidden block, distinct). If mhalf>=2pmax, Hall: subset size<=pmax sees at least mhalf−pmax>=pmax targets; subset >pmax sees all under (any target has <=pmax forbidding sources). Thus matching over to under legal. If all half-target classes ungrouped, supplying sources of over in rounded assignments ungrouped (normal same-type permutations), then previous one-forbid Hall for mhalf>=2 applies; if only one pair r2 or l2, previous special from opposite type bypass reroute remains legal because forbidden block same type, both targets other type. Singleton cases with h>=5 have >=2 pairs. 
Thus exact allocation of indivisible integer coordinate weights plus each special weight1 assigned v=e_k+e_l (both coordinates outside block). No implicit odd parity when these Hall gates fail.

## 5. Physical rank from quotas and two-stage deformation

EVEN: each scalar component support exactly U=D/h; true common pure pair eval list U gives all invertible scalar matrices simultaneously by coordinate witnesses per support and finite rank-open intersection. Fully independent h per mark as earlier.

ODD: before special coupled rows, integer components U support cells, half components U+1. Weight1 source label is penultimate in its class, so controls only ONE unordered pair of actual labels, producing 2 ordered physical cells p,q. Same-class labels occupy distinct M rows and distinct N cols, so p,q distinct rows/cols, true coordinate monomials coprime. Since both target coords outside source block, they occur in both scalar supports at p,q, not already excluded by partner. Supports for distinct half targets k,l differ: choose a non-designated singleton owner from ungrouped g0 (exists many). If g0 differs k,l choose head col class k; otherwise choose third class different from both. Cell distinct classes, never owned, chosen singleton not row0 avoids first augmentation, so excludes one target and not other. Thus exact support distinction. Apply previous odd mixing coprime polynomial theorem acad051… §4: first U−1 common actual pure marks leave two-dimensional kernels in each half support; p/q normalization iso and coprime f1,f2 nonempty opens via coordinate pure specialization; K_S≠K_T generically, last actual pure discrepancy f1g2−f2g1 nonzero; two genuine ordered-cell component couplings e_k+e_l kill both remaining 1D. Integer supports completed by same last point. Finite intersection for all disjoint coordinate pairs. Actual U pure products saturate D raw conormal, every prefix h. No artificial half weight individual rows: special direction genuine physical equation.
For either case, any u prefix or append yields exact augmented rank lower. Transfer in TWO stages as even-middle:
1. At η=0, nonzero combined rank minor with second added difference rows at ε0 persists some ε≠0, where second added rows genuine consequences of original FIRST-augmented chart. Thus preserve lower rank after removing second rows, selecting actual nonzero minor of first-augmented matrix at η0 and chosen ε and radial factors.
2. Fix those actual x/radial factors and vary η. This first-augmented nonzero minor at η0 persists at some η≠0 where first derived row0 equations true consequences of original ordinary tangent system. Hence genuine original marked lower matches raw/ambient universal upper. 
True unrestricted generic rank-open follows. Correct independent parameter transfers, not assuming second difference rows valid at arbitrary η trial. No finite rank computation. No result if class capacity/p_max parity or t<=N gate fails.

## 6. Genuine perfect ordinary arbitrary-q family with t>2A

Sorted perfect A<=B<=C, ell=AB/(A+B+C−2)>=1 reduced denominator h>=5, t=h ell. If t>A but t<=B and local theorem §1 conditions apply M=A,N=B,u=R−t, raw relation t(A+B−2)+hR=hAB gives true marked child full. Split largest C into genuine width-h slabs each t ordinary points, outside chosen-axis arms produce actual first-axis radial fibers over common freely varying actual core labels, others' arms stay own slab. Common physical rank-open intersection, full ordinary R, all ranks by removal/append and unrestricted minor. No proof of arbitrary t>N or missing local capacities.

EXPLICIT arbitrary-h family beyond even TWO-owner row method: take any even h>=16, p=h/2−1>=7. Choose v=1+h w with integer w large enough (e.g. w>=12), set t=v²=h n+1, n=(t−1)/h>=4h+10. Let integer k=(p−1) floor(2v/[3(p−1)]). Then k divisible p−1, k<=2v/3 and k>2v/3−(p−1)>v/2 because v>6(p−1). Let d=k v, so t/2<d<=2t/3; d divisible p−1 and d<=2(p−1)n=(h−4)(t−1)/h (h>=16 and t>=9 ⇒ (3/4)(t−1)>=2t/3). Put
 A=t−d,
 B=t+d,
 C=h(t−k²)−2t+2.
Then AB=t²−d²=t(t−k²) since d²=k²t. S=A+B+C−2=h(t−k²). Therefore ell=t/h=n+1/h exactly denominator h (v≡1), C≡−2t+2≡0 modh, perfect R=t C/h. Sorted: A>0,B>A; C−B=(h−3)t−h k²−d+2 >= (5h/9−11/3)t+2>0 using k<=2v/3,d<=2t/3,h>=16. Min A grows and actual ordinary t>2A because d>t/2; t<=B. L=A+B−2=2(t−1)=2hn EVEn gate f=n,δ0.
Coordinate allocation: r1 HIGH singleton, one LOW special L1 ungrouped (also designate g0 there), remaining h−2=2p LOW normal labels partition into TWO groups of p each. Each forbidden block size exactly half normal set, legal derangement swaps blocks. Choose integers c1,c2 between0,n with c1+c2=d/(p−1) (possible by exact capacity bound), construct these rows of p owners from each group, remaining all singleton. Thus M=A true row count t−d, actual p-owner rows (p grows with h), physical exclusions exact. All local gate hypotheses fulfilled. Ordinary width-h slab proof yields ALL ranks for every such h,v, genuine t>2A and arbitrary denominator/minimum, not a doubled-row bound artifact. No claim older external work absent; exact actual sufficient construction. This strengthens previous h-middle d<=n families to multiplicities growing with h.

## 7. Source and audit scope

- Physical duplicate perturbation CP0935 SHA5cb5bb4df12baa3fd0344e60068f77005cacd633d431f29798a808785dd3e8d7; earlier width4 physical chart SHA e965637893e0ab1d3e5437c0f4c28b865d265d0fbbaaedad2e9d49e1a188b5ef. Current p-owner perturb/all extra counts independently derived.
- Large even coordinate theorem f99e977fdf27751d3c577e51806dac4168df184eb98718f21732b52daf2d3c67; odd physical mixing acad05135f4262a1ac627bf7eccf86334c6d1488fcc99d483c720fa9db5a88ba; matched double even f5e23f58c416c7074c0cea2bcbe1911c5f57335e3bae6a0220aa1f06392ca4ca, odd 87ab38428c7d7ace0dc6f9c3d6fd171173af5cdd47b6185829ef60f74e3453dd. True previous arithmetic/interpolation pieces consumed under exact gates and with new block restrictions proved. Independent accepted audits required.
All mathematical symbolic, no new tensor test or checkpoint replay. Independent math review requested especially p-owner actual η extra constraints, d_k cancellation and whole-block forbids, odd Hall bound, two-stage ε/η, explicit t>2A arithmetic. No arbitrary AOP completeness or Lean assertion.
