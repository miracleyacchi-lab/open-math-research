# Joint-low hyperplane repair for an arbitrary retained physical product and conditional K≤1 residues

30 December 2026 JST. Candidate extension of the independently root-reviewed AOP-ExtremeFour-RelativeSeed-KGreaterOne-JointLowHyperplanes-NoWidth-20261230.md, SHA256 01d1df74f4344fbf5a179592393e354179b6eeb0813fd735f76700afaec121d1. This note changes the actual coefficient-space minrank incidence to a genuine matrix slice of an arbitrary retained product, and gives exact arithmetic for K≤1. Independent audit required. No claim of all skew shapes or full AOP.

## 1. Physical dimensions and general theorem

Let the actual full Segre factors be physical retained product Y=U_u⊗Z_1⊗…⊗Z_m, two large physical axes B,C of dims b≤c, and distinct actual last axis A of dim a. The Z list may be empty, every actual factor dim≥2. Set W_c=dim Y, D_Z=Σ(dim Z_i−1), D_Y=u−1+D_Z. Assume along a sequence
- a,u→∞, a,u≤b, c/b→∞;
- D_Y=o(c), D_Z=o(u b);
- M=W_c b, M/c→K finite positive.

Base V=Y⊗B⊗C dim N=M c, S=D_Y+b+c−2. Real critical rank for full format a X with X=N/(S+a); either actual adjacent integer p, k=floor(p/a), H=p−ka, q=N−p. Then
  S∼c, k/S→K, p∼a K c,
  f0=M−k∼K(D_Y+b+a−2)>0,
  f0=o(c), f0=o(u b).
Indeed M−X=M(D_Y+b+a−2)/(c+D_Y+b+a−2), and |k−X|≤1+1/a. Bounds follow from D_Z=o(u b), u,a≤b, u→∞, D_Y=o c and b=o c. S_core=D_Y+b−1 is projective dimension of actual core Y×B.

Conditional inputs: for every fixed integer v>0 needed below, the actual base V has true independent affine tangents at k+v (sufficient for all smaller owner counts). Then:
(A) If K>1, both true ordinary adjacent criticals and hence all ranks are eventually exact.
(B) If 0<K≤1, an actual mixed critical subsequence with σ/S→θ<K is eventually exact, where q=k S+σ, 1≤σ<S. Same-abundance cases require only k+1 base independent and are trivially exact as before. This is a conditional fixed-rank theorem: no claim θ≥K or full classification unless both actual adjacent ranks meet the conditions.

Unconditional usable new subdomain (with independently accepted prior results): if 1<K<2, the base independence input holds automatically as shown in §5. In particular the retained product need not have a single actual seed dimension ≥c/b. The proof works for changing factor count of Z, since all relevant projective parameter dimensions and pure products are physical, and the fixed-j bounds depend only on the displayed asymptotics. For K≥2 where an independent prior true floor/base lower is available, the conditional theorem likewise applies. No arbitrary fused Y treated as a single actual factor.

## 2. Uniform actual matrix slice rank for a sum of low coefficient forms

Use notation of prior proof §2 with low groups of k actual core Y×B marks, each annihilator L_l⊂(Y⊗B)^*, dim f0=M−k generic. Fix integer j≥1. For every nonempty support of t≤j nonzero forms ell_l in L_l, and for EVERY actual pure point z∈∏P(Z_i), restriction of sum ell_l to U⊗z⊗B has ACTUAL u×b rank>r_Y=floor(u/2), on one generic actual low tuple.

Proof: For a fixed nonzero representative z (if Z list empty the slice is all), the linear restriction map (Y⊗B)^*→(U⊗B)^* is surjective: ordinary tensor product contraction at a nonzero pure z. Among t tuples of full core forms, sum followed by this restriction is also surjective. The affine rank≤r_Y slice variety hence has dimension t M−(u−r_Y)(b−r_Y). Projectivize by common scalar, restrict each component nonzero. Varying pure z costs at most D_Z dimensions. Now impose each nonzero ell_l vanishes on its own k distinct actual pure Y×B core labels. Each such actual pure hypersurface has dim≤S_core−1 (no irreducibility assumption). Incidence excess dimension relative to full j k S_core actual low core mark product is bounded by
  t f0−(u−r_Y)(b−r_Y)+D_Z−1 <0,
since codim≥ub/4, f0=o(u b), D_Z=o(u b), t≤j fixed. Thus generic low tuples exclude ANY such nonzero supported tuple and ANY pure z with low rank, including sum zero. All supports finitely many; nonempty open of literal actual marks, plus ordinary core radix independence. This stronger statement does not assume generic z for the rank incidence: every pure z slice works, and no synthetic full Y directions occur.

It follows in particular that L_l form a true direct sum, and the true B-covector rank argument can be checked in the physical U directions for each fixed other Z slice.

## 3. Actual low forms, common section and defect theorem

Use C-rank cutoff r_C=floor(min(1,K)a/4), tending infinity. Every genuine low-cokernel form f_l is in L_l⊗C^* by its actual low C-arm constraints. Rank≤r_C variety dimension r_C(f0+c−r_C)−1 < p−k eventual: f0=o(c), p−k∼K a c, r_C≤min(1,K)a/4 and ≥1, r_C<min(f0,c) because f0∼K(D_Y+b+a−2)≥K b/2 and a≤b. Thus the identical incidence with the p−k additional *actual* base marks (each nonzero form cuts codim1) excludes all such nonzero low-rank forms on the generic actual tuple.

Over product base P(U)×∏P(Z_i)×P(C), for any fixed pure z_Z and C point c_0 where every f_l(c_0)∈L_l nonzero, a dependence of their B covectors is a kernel in U of a nonzero supported combination's U×B slice. Every such slice rank>r_Y by §2. Varying j−1 scalar coeff directions costs at most j−1; hence bad U codim≥r_Y+1−(j−1), uniformly in all z_Z,c_0. The union of C points where some f_l(c_0)=0 has codim≥r_C+1. Thus the true closed bad B-evaluation rank locus has total projective codim at least
  m0=min(r_C+1,r_Y+1−(j−1))→∞.
Varying other Z and C variables does not diminish this fiberwise U bound in the good C stratum; on bad C union use its own codim. This is identical codimension conclusion of previous §4, now with every factor still physical. On its complement, independent j actual B-linear equations have irreducible projectivized kernel-bundle section of dim S−j. Bad strata dimension≤S−m0≤S−j−1. Any actual multilinear form vanishing on good section yields unique scalar regular coefficients of the j forms (same multidegree line bundle on actual projective product); normal codim≥2 extension via polynomial affine charts and projectivity then forces constants, as in prior exact §4. The true actual pure section spans the common linear kernel. No arbitrary fused normal directions or independent-normal assumption.

All subsequent previous §§5–7 apply literally: generic low fixed tuple T0=j k, F_l actual low tangent-and-T0-radial annihilator dim p−T0+σ. Actual form tuple incidence bounds every bad label count among other radials B_bad≤floor[j(σ−1)/(m0−j)]=o(S); all extra points constrained common section dim≤S−j, bad points ≤S−m0. At any high group k+v, actual B-arm evaluation simultaneously has rank j on each nonbad owner; original radial annihilation ensures quotient well-defined. True combined scalar relation map on common kernel rank≥j(k+v−B_bad−1), and if this ≥κ_v=vS−σ, last κ_v actual mark defect incidence gives true joint affine cone dimension≤jσ−A for defect≥A. Exact penultimate rank charts require (k+v)S≤N−[(j+1)k+v], true in mixed case since p∼a K c≫c and κ_v=O(c) for fixed v. The unique prior high decomposition and physical owner scalar last motions are unchanged. For j-low sets, actual coker bundle argument gives u0≤A(H'−floor(L'/j)), where H' high root count, L' low, A minimum of maximum joint defect. If H'≤floor(L'/j), contradiction to any positive primal and dual kernel. The identical proof uses low-only symmetry, no uniform high rank-type interchange, and actual independent per-block velocity parameters only.

## 4. Grouping arithmetic, including K≤1 conditional range

As before H/a=σ/S+O(1/a) at actual adjacent critical p. For K>1 choose δ=min((K−1)/4,1/8)>0. When σ/S≥1−δ, j=1, excess v≤2, H'=ceil(H/2)≤floor(a/2) since H<a; E_1 rank room k+v−B_bad−1≥κ_v follows k/S→K>1+δ≥κ_v/S. Otherwise take fixed j with j(K−1)>1 and group excess≤j+1, H'=ceil(H/(j+1)), so (j+1)H'≤H+j≤a eventual. Then true evaluation E_j room j(k+v−B_bad−1)/S→j K>j+1≥κ_v/S. Both signs uniformly.

For 0<K≤1 and fixed limiting θ=σ/S<K, choose fixed j with j(K−θ)>2. Choose integer v satisfying
  (j+1)θ < v < jK+θ, v≥1.
The interval has length j(K−θ)>2 so a positive integer exists, including θ=0 where v=1 suffices if jK>1. Group H excess actual owners into H'=ceil(H/v) high slots with excess v except last positive residual ≤v; all remaining a−H' low k slots. Because H/a→θ and (j+1)θ<v, eventually (j+1)H'≤a (integer condition, not limiting equality). For any present v'≤v,
  κ_{v'}/S=v'−σ/S→v'−θ≤v−θ<jK,
while j(k+v'−B_bad−1)/S→jK. Thus exact E_j and F_j hold and physical full expected rank follows. This includes K=1 and θ<1 when actual base lower holds. θ≥K is NOT covered by this arithmetic. At θ→1 or K→1 from a changing side with exact evaluation margin absent, do not infer a result.

## 5. Truth of base lower in new near-boundary retained product range

Base V=(Y,B)×C uses actual core of dimension M and projective degree S_core, last c. Real critical base rank R=M c/(S_core+c)=N/(S+1). Its real deficiency M−R=M S_core/(S_core+c), ratio to S_core→K, since S_core=o(c).
For 1<K<2, each of its actual adjacent integer ranks p_base has q_base=M−p_base in [S_core+1,2S_core−2] eventually. If retained Y contains ≥2 actual factors then core Y×B has at least 3 actual nontrivial factors, and the independently accepted actual near-boundary all-rank theorem (AOP-NearBoundary-Arbitrary-Active-Subset-OneAxis-Mixed-Rank.md, with its independently audited original near-boundary normal theorem) applies to exactly these q_base. Thus this base true ordinary floor is independent, not a presumed generic AOP rank. If retained Y has just one actual factor U, min u→∞, K>1 implies strict balanced base as in previous primary proof; use independently accepted min≥161 true lower. In either case R−X=N(a−1)/[(S+1)(S+a)]∼K(a−1)→∞, so k+v≤floor R for every fixed v, genuine affine tangents independent. This proves the unrestricted all-rank conclusion of §1(A) for 1<K<2 under these actual dimension hypotheses even without a seed≥c/b.

Additional true sufficient base gates for K≤1, where floor R may itself be defective:
- For any core with all actual pure factors, at r≤c, true ordinary independent tangent at rank r if M−r≥S_core and ordinary independent core radials with each projected tangent rank S_core. This follows directly: r independent last C vectors give disjoint projected base tangent summands over radial-fiber quotient. At fixed generic r core marks, each own affine tangent dim S_core+1, add r−1 actual other pure radials until ambient; if M−r≥S_core, the reduced projected tangent dimension is S_core, and simultaneous generic opens. Thus at r=k+v this sufficient gate is literal k+v≤c and f0−v≥S_core.
- In particular for fixed K<1, k/c→K implies k+v≤c eventually. If liminf K(1+(a−1)/S_core)>1, then f0/S_core∼K(1+(a−1)/S_core)>1 with uniform margin (S_core→∞), and f0−v≥S_core. This gives actual independence for every fixed v. Combined with θ<K yields the claimed exact critical-rank subfamilies even when base is itself unbalanced.
- For K=1 or other exact boundary ratios the same literal gate can be checked directly, or use above actual near-boundary theorem at r=k+v if core≥3, q'=f0−v∈[S_core+1,2S_core−2], and r(S_core+c)≤M c (the latter follows for fixed v from R−X→∞). If core only 2 actual factors and actual base strictly balanced with min→∞ consume the prior true min≥161 lower; inclusive/unbalanced direct gate separately. No claim of unconditional lower merely from K≤1.

These are sufficient scope conditions; no claim they exhaust all extreme profiles. The main new geometry is genuine multi-factor matrix-slice minrank and joint pure-section spanning, with no requirement of a fused arbitrary core, irrational-period condition or true independent conormal spaces. No Lean, H3 remains paused.
