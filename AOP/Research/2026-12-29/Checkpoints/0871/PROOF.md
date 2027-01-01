# Exact fixed-format binary room dispatcher and minimal actual mixed-transfer gate (any factor order, especially n=4)

Mathematical theorem and exact arithmetic algorithm; independent audit requested. Consumes CP0806 actual marked-core one-sided Schur/Hall theorem (PROOF SHA472be6c93ca68866553313d976ca308b7c8111393c7ba1d0eb9a6e49f4985390, independent audit SHA7e785f86bc6eea45be1ace9ebf2e63f6daf9a0671e8231f2d38077fff1786805). It strengthens the earlier conditional arithmetic loss≤order−2 for room±1 to an EXACT minimum and reduces the actual four-factor residual transfer to two checkable span conditions. It does not prove the necessary marked child local ranks or those physical span conditions for every format. Thus not global AOP, not Lean. No new tensor numerical evidence claimed by arithmetic algorithm replay.

## 1. Exact arithmetic across arbitrary prescribed dimensions/ranks

Consider Segre product vector dimensions d_1,...,d_n; strip width1 factors if desired in original format (they contribute no core directions). Let D_total=1+Σ_i(d_i−1), N=Π_i d_i. Choose ANY split axis of width d=d_i≥2, core W=⊗_{j≠i} A_j of dimension P=N/d, reduced pure tangent dimension G=Σ_{j≠i}(d_j−1)=D_total−d. G≥1 (G=0 is linear/trivial). Let r be prescribed ordinary rank 0≤r≤P, H=P−r≥0. If r≥P then full ambient already possible by taking the P complete pure core coordinate basis marks, their split-axis variation fibers span C_d⊗W; no arithmetic dispatcher needed. Thus H≥0 is the meaningful marked model and r=0 trivial. Total room
     R=dH−Gr=N−r D_total.
Upper critical r=ceil(N/D_total) gives R≤0; lower r=floor(N/D_total) gives R≥0.

Any nontrivial block split with widths d_i'>=1 summing d, ordinary owner populations s_i>=0 summing r, has child arithmetic rooms R_i=d_i' H−G s_i. Width1 split child is ABSOLUTELY admissible: physical split-factor mark lies in its nonzero 1-dimensional summand (projective point), and its marked group map defined exactly as any width. We are not assuming a theorem stated only for ≥2-dimensional vector factors applies; actual child geometry must be proved with this definition. If all child marked group ranks are expected, the baseline mixed loss before transfer equals
     min(P_+,P_−)=(Σ_i|R_i|−|R|)/2,
where P_+=Σ max(R_i,0), P_−=Σ max(−R_i,0). If all rooms same sign including zeros, loss zero. This is arithmetic conditional on true local ranks; actual child ranks may be defective, as CP0806 distinguishes.

Coarsen any nontrivial partition into two NONEMPTY groups by choosing any one child and its nonempty complement. Widths/populations add; complement room signed sum, hence its absolute value ≤sum abs of combined rooms. Thus binary coarsening never INCREASES mixed arithmetic loss. Binary partitions are among allowed partitions, so the minimum mixed arithmetic loss over ALL nontrivial splits is exactly the minimum over binary splits. This coarsening is only for arithmetic optimization, NOT an inference about geometric rank; a merged child can need quite different actual proof.

For binary width 1≤u≤d−1, population integer 0≤s_1≤r, first child room x=uH−G s_1, other R−x. Mixed loss is EXACT distance from x to closed sign interval [R_−,R_+], R_−=min(0,R),R_+=max(0,R): zero inside; if x<R_− loss R_−−x, if x>R_+ loss x−R_+. For integer loss budget L≥0, exact necessary/sufficient allowable integer population interval
    max(0,ceil((uH−R_+−L)/G))
      ≤ s_1 ≤
    min(r,floor((uH−R_−+L)/G)).
Thus for arbitrary given vector dimensions/rank, any chosen axis, widths may be optimized by this actual arithmetic criterion. No separate real rounding relaxation.

### Residue criterion and population bounds
Let z=(uH mod G)∈{0,...,G−1}. If R<0, uH/G<r (since u<d and dH<Gr, H≥0), floor and ceil of uH/G both valid populations in [0,r]; nearest room candidates z and z−G (second omitted when z=0) suffice. If R≥0 and uH/G<r, same. If R≥0 and uH/G≥r, choose s_1=r: x=uH−Gr∈[0,R], loss already0; z≤x≤R. Thus clamping floor/ceil to [0,r] never invalidates optimum from residue criterion. H=0 also fine, z=0 and s_1=0 loss0. For R≥0, loss=min(max(0,z−R),G−z) (z=0 gives0). For R<0 loss=min(z,max(0,G−z+R)) (z=0 gives0). Equivalently for ANY loss budget L,
  z accepted iff z ∈ [0,R_++L] OR z ∈ [G+R_−−L,G−1],
  intersections with [0,G−1] understood.
If |R|≥G−1 all residues accepted even L=0. More generally if two intervals overlap or touch all residues accepted. Thus exact residue acceptance including population bounds, not just congruence proxy.

## 2. Logarithmic arithmetic dispatch, no width-sized scan

Let n0=d−1 (#proper width choices), want count of widths 1..n0 with residue z<T, 0≤T≤G. Define floor sum
   F(n,m,a,b)=Σ_{i=0}^{n−1} floor((a i+b)/m), n≥0,m≥1,a,b≥0.
Then count of residues<T in width prefix 1..n0 is
   n0−[F(n0,G,H,H+G−T)−F(n0,G,H,H)].
Proof difference of two summands is exactly 1 if (uH mod G)≥T else0. Endpoints T=0,G exact. Count accepted union by two intervals via these prefix counts (if overlapping/touching, entire prefix). 

Exact Euclidean floor-sum evaluation:
 - reduce a,b to remainders mod m, adding (a//m)n(n−1)/2 and (b//m)n to result;
 - now 0≤a,b<m. Put y=a n+b; if y<m sum0. Else a>0, n'=floor(y/m), b'=y mod m. Residual F(n,m,a,b)=F(n',a,m,b').
Proof count lattice points under floor graph: for each j=1..n', number of i satisfying a i+b≥m j is n−ceil((m j−b)/a), nonnegative (can be0 for final j). Reverse j=n'−i': m n'=a n+b−b', so ceil((m j−b)/a)=n−floor((m i'+b')/a). Sum yields recurrence. New modulus a<m; Euclidean iteration O(log m) arithmetic steps. 

Minimum binary loss integer ∈[0,G−1]; existence for budget L monotone by interval extension. Binary search L using exact count on n0; then retrieve actual width by binary search smallest prefix with positive accepted count. At that u choose min-loss among clamped floor/ceil and endpoints 0,r, verify actual x and loss. Thus O(log G) budget checks each O(log G), O(log d) prefix recovery, no enumeration of potentially enormous d. Across original n axes choose minimum among permitted (d_i≥2,G_i≥1). This is a complete arithmetic optimizer over nontrivial variable-width block partitions of one axis by coarsening, no claim about actual transfer until child local ranks checked. 
Attached implementation verify.py gives exact floor sum and residue dispatcher; its replay compares against small exhaustive arithmetic ranges and huge symbolic-width examples. No tensor matrix calculations.

## 3. Closed-form exact minimum for room ±1, arbitrary number of factors

Assume |R|=1,d≥2,G≥1,H≥0. Then gcd(H,G)=1 and gcd(d,G)=1. r≥1 since d≥2 excludes r=0 here. If H=0 then r≥P trivial actual saturation; arithmetically R=−1 forces G=r=1 and loss0 via width G. Otherwise H≥1. In particular d=G impossible. For d>G, choose width u=G (proper even if G=1), population s_1=H. It has room0; H≤r because ((d−G)H−R)/G = r−H≥0 for H≥1. Other child room R. Same-sign loss0, exact minimum.

For 2≤d<G set j=floor(G/d)≥1, u=G−jd. Coprimality means 0<u<d. Choose population
     s_1=H−j r.
It is an integer in [0,r]: use dH−Gr=R to get
     d s_1=u r+R,   d(r−s_1)=(d−u)r−R,
nonnegative because u,d−u,r≥1, R=±1. Its room
     uH−G s_1=−j R,
complement room (j+1)R. For upper R=−1, small width u child positive room j (receiver), large complement negative −(j+1) (donor); for lower R=+1 reverse signs, small width donor j, large complement receiver j+1. Exactly mixed loss j, not only upper bound.

Optimality over ALL nontrivial child partitions: a zero-room child impossible since gcd(H,G)=1 and 0<u_i<d<G. For upper R=−1, total of ≥2 nonzero negative integer rooms cannot equal−1, so some positive room x must occur. If 1≤x<j, multiply its room by d:
    d x ≡ u_i dH ≡ −u_i (mod G),
so u_i≡G−d x (mod G), unique residue >d since d x≤d(j−1)<G−d; contradiction with 1≤u_i<d. Thus total positive room≥j. For lower R=+1 analogous some negative room −x with 1≤x, d(−x)≡u_i (modG), same contradiction below j; total negative magnitude≥j. Hence exact minimum j among every nontrivial split. This gives smallest arithmetic mixed deficit for this axis, not a lower bound on actual achievable tensor rank deficit (physical transfer may repair all).

Choose largest axis d=max d_i. Ratio G/d=(D_total−d)/d decreases with d, so largest d minimizes this exact arithmetic loss across axes (ties harmless). If d>G, some same-sign split; if d<G then all axes also d_i<G_i (equivalently 2d_i<D_total), so all nontrivial same-sign first splits arithmetically blocked. For n factors, G=Σ_{other}(d_i−1)≤(n−1)(d−1)<(n−1)d, hence j≤n−2 (integer, and j≥1 blocked). For n=4 exact j∈{1,2}; d=2 possible, width1 proper permitted. This proves previous upper bound is actually the exact best mixed arithmetic loss for chosen largest axis in room±1.

## 4. Actual marked child geometry: the remaining structural gate

The arithmetic split above does not assert local maximal rank. Fix an actual common labelled core tuple p_l (r pure vectors in W), S=span(p_l) with required dim S=r. Define reduced actual core tangent U_l=(T_aff,p_l+S)/S ⊂ W/S, require dim U_l=G (this is additional property, not automatic). Pick C_d=C_R⊕ C_D of actual widths (the computed small u and large d−u for upper; reverse room roles for lower). Assign disjoint actual owner groups of counts s_1 and r−s_1 (matching chosen room signs) with actual nonzero split-axis marks r_l in their own summand. True local child span includes BOTH its ordinary full tangents and simple split-factor fibers from ALL r core marks (including owners of other child):
    C_i⊗S + span{ r_l⊗ T_aff,p_l : l in its owner group }.
Thus after quotient by C_i⊗S, actual group map
    J_i: ⊕_{l∈group_i} U_l → C_i⊗(W/S),
    (z_l)↦Σ r_l⊗z_l.
A child is a MARKED mixed interpolation problem, not merely ordinary secant nondefectivity of the smaller vector format. Require actual receiver injection (rank G s_R), actual donor onto (rank d_D H) and each U_l full G, with same core points S, all exact. These conditions make receiver coker Q and donor kernel K have true dimensions:
 upper R=−1: dim Q=j, dim K=j+1;
 lower R=+1: dim Q=j+1, dim K=j.
At width1 this precise marked map still applies; no assumption of nontrivial factor internal tangent needed. If actual local rank lower, cannot just insert arithmetic j; CP0806 general diagnostic with fixed defect applies instead. All-group local geometry remains a genuine open proof issue in arbitrary formats.

Allowed physical moves are exactly each donor owner split mark shifted from r_l∈C_D to r_l+w_l with independent w_l∈C_R. Marks remain nonzero since original donor component unchanged. Full split-axis tangent span C_d⊗S stays fixed, actual receiver group J_R unchanged. CP0806 block triangular formula gives actual rank gain
    rank Φ_w,   Φ_w:K→Q,
    Φ_w((z_l))=π_Q Σ_{l∈donor} w_l⊗z_l.
Thus the actual controllable linear matrix family
    L_phys = span{ γ_{l,w}: z↦π_Q(w⊗z_l) },
where w may run a basis of receiver factor and l all actual donor owners, is precisely all feasible transfer maps (each coefficient independent across owner/receiver, no extra independent matrix entries assumed). It is a LINEAR SUBSPACE at the fixed common core/marked-group configuration: dependence on each w_l is exactly additive/linear because only the split-label mark is displaced and C_d⊗S is fixed, so this also is its exact first-derivative space at zero. This is not an assumption that the span of different nonlinear base configurations is controllable. Recovering expected full affine rank iff some actual map rank j. For arbitrary order use CP0806 full Hom/Hall or literal minors. For FOUR factors largest axis gives j≤2, and the following much smaller exact criterion suffices, even when receiver coker functional rows tied across w.

## 5. Exact small-rank physical transfer criterion

Let I=sum_{Φ∈L_phys} im Φ⊂Q (actual output span), Jrow=sum_{Φ∈L_phys} row(Φ)⊂K* (actual input covector span). For j=1, attainable rank1 iff either I≠0 or Jrow≠0, equivalently both. For j=2, attainable rank2 iff dim I≥2 AND dim Jrow≥2. Necessity obvious. Sufficiency uses elementary exact classification of a linear space of matrices all rank≤1 (works any field): choose nonzero rank1 A=x⊗f; any nonzero B=y⊗g must have x,y dependent or f,g dependent, since otherwise A+B has rank2 (choose inputs realizing independent dual coordinates). If there existed B with image different line from A, it must share f line; and C with row different line from A must share x line. Then B+C rank2, contradiction. Hence all maps share common image line OR all maps share common row line (or space zero). Conversely either condition forces rank≤1. This establishes rank≥2 when neither common obstruction occurs, for the actual linear space L_phys, not arbitrary independent entries. At min target/domain dimension2 (upper Q2,K3; lower Q3,K2) rank≥2 is exactly j saturation. Classification invalid if seeking rank≥3; no overclaim.

The spans can be written directly in actual marked child geometry, without enumerating all possible displacement coefficients. Write P_l:K→U_l⊂W/S for projection of actual donor relation to owner l; set
    Z_D=Σ_l P_l(K) ⊂ W/S,
    Z_R={z∈W/S : w⊗z∈im J_R for all w∈C_R}.
Then output annihilator in Q* equals
    A_out=Q* ∩ (C_R*⊗ Z_D^⊥)   (view Q* inside (C_R⊗W/S)*),
since λ kills every physical γ iff λ(w⊗P_l z)=0 for all actual l,w,z. Common physical kernel
    K_invis=K∩⊕_{l∈donor}(U_l∩Z_R).
Indeed all γ kill z iff each owner component is invisible for every actual receiver direction. Thus
    dim I = dim Q−dim A_out,
    dim Jrow = dim K−dim K_invis.
Upper j=2 (K3,Q2) needs A_out=0 and dim K_invis≤1; lower j=2 (K2,Q3) needs dim A_out≤1 and K_invis=0. j=1 simply nontrivial visible output or equivalently a nonzero individual owner map. For actual basis coordinates, compute span of columns from γ_{l,w} and span of rows, not a search over nonlinear assignment matrices. A witness of two independent physical output vectors and two independent actual donor covectors suffices; they may be established by different nonempty rank-opens on SAME unrestricted common labelled core and split-mark parameter product (genuine local rank hypotheses maintained), then intersection supplies simultaneous conditions, by CP0806. No need prove all Hom or independent scalar rows in this tiny rank case. This respects tied functional rows.

Consequently for R±1 FOUR factors, after selecting largest axis by §3, the SMALLEST arithmetic mixed deficit is 1 or2 if blocked. The remaining geometric obligation under this best binary split is exactly: (a) actual compatible marked child ranks and radials (not ordinary unmarked smaller-format rank); (b) the physical visibility spans above. Solving (a) does not itself solve (b). Failure of this profile's local ranks or transfer does not imply the original format defective—other profiles or higher-order moves may work. Conversely actual (a)+(b), with CP0806, suffices for relevant critical rank; if R=−1 upper and exactly one total tangent dependency, delete a point block as previously to get adjacent independent lower and hence all ranks. For R=+1 lower, one extra pure point outside its actual hyperplane spans ambient (pure tensors span whole), then all ranks. Multiple nonunit rooms may need larger transfer proof; arithmetic dispatcher remains exact, but actual j≤2 criterion only for that target rank. No generalized AOP closure asserted.
