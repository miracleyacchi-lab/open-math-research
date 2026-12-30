# Extreme four actual factors, retained seed ratio K>1: genuine j-low joint hyperplane and coker-motion repair

30 December 2026 JST. **Mathematical proof candidate pending independent audit.** This is a physical multilinear rank construction, not a formal Lean result or a complete AOP assertion. It removes the previous numerical X/S>3/2 threshold for the following four-factor extreme-aspect family, using a joint incidence argument with j fixed low groups rather than postulating extra independent entries. It does not cover K=1 as a changing boundary without further gates, bounded last factor, or arbitrary retained multi-factor core.

## 1. Statement, scope and ordinary rank input

Take a sequence of four actual vector dimensions (a,u,b,c) with a→∞, u→∞, a,u≤b≤c, c/b→∞, and
  ub/c → K, 1<K<∞.
Then all secant tangent ranks are expected for sufficiently large members of the sequence, assuming the independently audited true ordinary three-factor floor classification for sufficiently large min-axis (the accepted min≥161 lower theorem). No use of its inherited H3 ceiling theorem. The relative-seed retained-product problem K∈(1,1.5] is exactly within this four-factor case: if retained actual seed u≥(1+ε)c/b and retained product W_c/(c/b)→K≤1.5, any further physical factor of size≥2 would force W_c/(c/b)≥2(1+ε)>2. Thus no extra retained factor eventually. This new proof uses the single actual retained vector axis U of dim u, not its arbitrary fused substitute.

Choose genuine LAST factor of dimension a. Base is V=U⊗B⊗C with dims u,b,c. Denote M=ub, N=ubc, S=u+b+c−3, X=N/(S+a). For either actual adjacent critical integer p=r=floor/ceil(aX), put k=floor(p/a), H=p−ka, q=N−p. We have
  S∼c, X/S→K, k/S→K, p∼a K c, f0=M−k=O(b), f0>0.
Indeed N=M c, X=M c/(c+u+b+a−3), so M−X=M(u+b+a−3)/(c+u+b+a−3)∼K(u+b+a−3), and |k−X|≤1+1/a. This is ORDER b, not order a; the proof below does not assume f0<b. In particular f0≥b/2 eventually, f0=o(c) and k<M.

The base (u,b,c) is strictly balanced eventually: c/(ub)→1/K<1 and (u−1)(b−1)/(ub)→1. Its min u→∞ and b<c. Thus the true floor of N/(S+1) is independent by the pinned prior min≥161 lower result. For ANY fixed integer v (not a growing v),
  N/(S+1)−X=N(a−1)/[(S+1)(S+a)]∼K(a−1)→∞.
Hence k+v actual affine tangents independent eventually. Also for any fixed j,v, T_v=(j+1)k+v and
  (k+v)S≤N−T_v
eventually: p∼a K c≫c, (k+v)S−q=O(c) in the mixed case below, T_v=O(c), so N−T_v−(k+v)S=p−T_v−[(k+v)S−q]>0. This gives exact room for the initial independent tangents and other simple marks by genuine pure spanning.

If H=0, or q≤kS or q≥(k+1)S, standard true last-basis grouping with k,k+1 owners has all local signs compatible and gives expected rank (base tangent independence just proved, plus adding other actual pure radial marks in the quotient). Thus suppose 0<H<a and q=kS+σ, 1≤σ<S. Then the high excess-v group has actual kernel dimension κ_v=vS−σ; low group occupancy k has actual coker dimension σ. Signed room HS−aσ=p(S+a)−Na, absolute value≤S+a. In particular H/a=σ/S+O(1/a).

We prove a genuine j-low repair for each fixed j and grouping with these actual occupancies. Section 8 chooses j and v and proves the asymptotic evaluation room. No claim that an arbitrary j without gates suffices.

## 2. Low-group core coefficient spaces: every nonzero tuple sum has high actual matrix rank

Fix any j disjoint prescribed low owner groups, k actual marks each. Their projected core marks (U,B), forgetting C, are generic pure rank-one matrices of actual dimensions u,b. Let L_l⊂(U⊗B)^* be the annihilator of the k independent actual core radials of group l, dim f0=M−k. For all sufficiently large formats at fixed j, on a generic actual low-owner tuple we have:
  for EVERY nonzero tuple (ell_1,...,ell_j) with ell_l∈L_l,
  rank of the ACTUAL u×b matrix form sum_l ell_l > r_Y=floor(u/2).
This includes sum zero as prohibited, so these coefficient spaces form an actual direct sum.

Proof by incidence, including zero components. Fix nonempty support I⊂{1,...,j} of t labels; each ell_l for l∈I nonzero. In full core matrix ambient dim M, the affine variety of t-tuples whose sum has matrix rank≤r_Y has dimension
  (t−1)M+r_Y(u+b−r_Y)
because the sum map is a surjective linear map with kernel dim (t−1)M, and the usual rank≤r_Y matrix dimension follows by factorization or row-space/column coordinates. Use projectivization by the one common scalar (not by t separate scalars), dimension at most this minus1; remove zero components. For such fixed ell_l, the actual pure projective core hypersurface ell_l=0 has dimension at most D0−1, D0=u+b−2, because ell_l nonzero on the Segre's linear spanning set. It need NOT be irreducible. Hence each of its k actual core marks costs one dimension; marks in other groups arbitrary. The excess incidence dimension over full j k D0 mark parameter is at most
  t(M−k)−(u−r_Y)(b−r_Y)−1
  =t f0−(u−r_Y)(b−r_Y)−1<0.
Indeed (u−r_Y)(b−r_Y)≥ub/4, f0=O(b), t≤j fixed and u→∞. Thus no such tuple on a nonempty generic core mark open, simultaneously all supports. Independence of each group's k core marks is also generic by actual pure spanning; both lift to full actual U,B,C tuple. No assumed arbitrary Grassmannian point or generic matrices chosen in a nonphysical way.

## 3. Every genuine low-cokernel form has growing C rank

At a fixed actual generic low group of k owners, a multilinear form f annihilating its full affine tangents must annihilate each C-axis fiber x_i⊗C through its actual core mark x_i. Therefore f∈L_l⊗C^*, viewed as a linear map C→L_l. Actual low-cokernel forms also vanish on every other original p−k pure mark. On the generic full p tuple every nonzero such f has
  rank(C→L_l)>r_C=floor(a/4)→∞.
Proof: fixed true low owners, projective variety of maps rank≤r_C in L_l⊗C^* has dimension≤r_C(f0+c−r_C)−1. This formula valid eventually since r_C≤min(f0,c); f0≥b/2 and a≤b, c≫b. Every nonzero f cuts a proper actual pure base hypersurface of dimension≤S−1, even if reducible. Thus incidence with the p−k other full actual pure points has excess dimension at most
  r_C(f0+c−r_C)−1−(p−k)<0,
since f0=o(c), p−k∼a K c and r_C≤a/4. This excludes ALL these low-rank forms, not just a generic form. Uniform over every low tuple in its true generic rank chart, and finitely many low groups. No assumption about generic f inside its coker. This uses only the C-arm constraints and actual point zeros, so remains true with all additional low derivative constraints.

## 4. A genuine joint j-form pure section, irreducible main stratum, span

For any fixed actual low groups satisfying §2 and any j nonzero true forms f_l∈L_l⊗C^* of ranks>r_C, consider base projective coordinates (y,z)∈P(U)×P(C). Each gives B covector f_l(y,−,z). Let Z be the actual closed rank-drop locus where these j covectors fail independence. Uniformly for every such form tuple,
  codim Z ≥ m0=min(r_C+1, r_Y+1−(j−1)) →∞.
Indeed the C loci f_l(−,−,z)=0 have codim>r_C in P(C), by their actual matrix map ranks. Outside their union, all f_l(z) are nonzero ell_l∈L_l. A rank drop means some lambda∈P^{j−1} with sum lambda_l f_l(z) annihilating y on its U slot (identically on B). The sum is a nonzero matrix of rank≥r_Y+1 by §2, even if some lambda zero. For fixed lambda,z its kernel in P(U) has codim≥r_Y+1 (empty allowed). Varying lambda costs at most j−1 dimensions; varying z costs the full C dimension. Thus the stated uniform codimension, including C exception sets. In particular m0>j and m0≥2 eventually.

The true common pure zero set in X=P(U)×P(B)×P(C) over the good open P(U)×P(C)\Z is the projectivization of the vector bundle of kernels of the j independent B covectors (a map to a rank-j bundle). Nonempty because b>j. It is irreducible of dim S−j; call it X_good. All other points of the common zero set lie over Z and have dimension at most S−m0≤S−j−1 (even allowing every B direction). This is enough: there may be other components but all lower dimension. No complete-intersection factoriality assertion.

Crucial true spanning claim: affine actual pure representatives of X_good span precisely ∩_l ker f_l in V. To prove, let h be any multilinear (trilinear) form vanishing on those representatives. At each good (y,z), its B covector annihilates the kernel of the j independent B covectors, hence uniquely
  h(y,−,z)=sum alpha_l(y,z) f_l(y,−,z).
The coefficients alpha_l are actual rational scalar functions on P(U)×P(C), regular on the entire good open: all covectors are sections of the same B^*⊗O(1,1), so in a local trivialization a nonzero j×j B-coordinate minor solves uniquely by Cramer's rule; under coordinate rescaling coefficients unchanged, and neighboring minors agree by uniqueness. Since Z has codim≥2, each such rational function extends across Z. Elementary verification on every standard affine product chart: it is a fraction of relatively prime polynomials; any nonconstant denominator irreducible factor would give a pole along a height-one divisor at whose generic point the complement codim≥2 cannot contain it, impossible. Thus polynomial regular on each chart, gluing globally. A regular scalar function on the projective product is constant (restrict to all projective lines in each factor, constant). Hence h is a constant linear combination of f_l, equality on dense open implying equality of the actual trilinear forms. Taking annihilators proves spanning. The f_l themselves independent by §2 (their disjoint core coefficient spaces) or by good B-evaluation independence. No fictitious independent conormal rows used.

Consequences for uniform dimension arguments: all eligible added marks on joint zero set have dimension≤S−j, and those with bad B-evaluation rank have dimension≤S−m0. For any linear map on the common kernel whose image is not contained in a specified proper subspace, the dependent-event mark set has dim≤S−j−1: on the main irreducible good section it is a proper closed subset by spanning, and on bad strata the above smaller bound applies. This is the exact replacement for single irreducible hyperplane incidence.

## 5. Uniformly few bad B-evaluation owner labels for every form tuple

Fix j low groups (T0=j k actual low-owner labels) in the generic rank chart of §2. For each l define F_l as actual annihilator of its full k affine tangent sum plus ALL T0 actual low radial marks. Its dimension is
  D_F=N−T0−kS=n0+σ, n0=p−T0.
Indeed the true low tangent dimension k(S+1), and T0−k other actual generic pure radials add independently by the room in §1, actual spanning. F_l⊂L_l⊗C^*. No requirement these F_l equal each other; only parameter product dim Σ(dim F_l−1).

Consider arbitrary tuples of nonzero projective forms [f_l]∈P(F_l), restrict to ranks>r_C (valid on generic final data §3), and the n0 remaining actual pure base marks where all f_l vanish. For fixed form tuple §4 joint zero dimension≤S−j. Each marked point with bad B-evaluation rank lies in lower-dimensional locus ≤S−m0. Thus if a specified set of t extra labels are bad, total incidence dimension over fixed initial low tuple ≤
  j(n0+σ−1)+(n0−t)(S−j)+t(S−m0)
  =n0 S+j(σ−1)−t(m0−j).
Hence on generic actual extra marks the number of bad labels for EVERY eligible form tuple is at most
  B_bad=floor[j(σ−1)/(m0−j)] = o(S)
for each fixed j. If the bound exceeds n0 harmless; eventually it is o(S). This includes ANY high group labels (all outside these chosen low groups). Justification of genericity uniform over initial low tuples: all rank and L_J minrank conditions define nonempty actual opens; dimensions above uniform there, adding their T0 S parameter dimension yields the same negative excess for t>B_bad. Finitely many subsets of labels; incidence constructible, projection of dimension less than actual p S is nondominant; complement of its closure gives nonempty full actual tuple open. Similarly the rank-min exclusion §3 is uniform. Thus this is truly a bound for every cokernel form tuple on one generic unrestricted actual p tuple, not genericity of f or conditioned high marks assumed.

## 6. Joint evaluation map for actual high relation and its uniform defect stratum

Fix one high group of k+v true owners, v≥1 fixed, and j distinct low groups of k owners, T_v=(j+1)k+v total distinct initial actual labels. Choose these initial marks generically. Quotient their radials, W0=V/(their true independent radial span). High reduced tangent spaces A_i (i=1..k+v) direct of dim S each; each low reduced tangent sum C_l^0 direct of dim kS; each C_l^0+A_i direct. These are true affine tangent independence for k+v or k+1 actual owners from §1, plus other generic actual radials up to room (k+v)S≤N−T_v. Low group L_J retains actual minrank property §2. Let n=p−T_v, F_l=(C_l^0)^ann in W0*, dim n+σ, viewed as true forms on V and F_l⊂L_l⊗C^*.

First n−κ_v extra actual marks give penultimate quotient W_pen of dim (k+v)S with high direct sum filling W_pen, each C_l^0 still injective. Final κ_v additional actual radials give independent subspace K in W_pen and Q=W_pen/K of dim q. High reduced relation is K under its true direct decomposition, each low coker dual F_l' of dim σ consists of F_l forms vanishing all n extra marks. C_l^0+A_i spans Q finally; rank charts all nonempty generic from actual pure spanning. We restrict to these charts; no arbitrary quotient substitution. The actual last-axis relation block map against a true low form f_l is given by the components f_l(x_i) for the actual unique decomposition x=sum_i x_i in the high direct sum, with final component redundant since total f_l(x)=0 for x∈K. It is exactly independent high OWNERS' scalar physical last-coordinate motions toward that low slot. No independence among entries asserted.

Let j nonzero true f_l∈F_l'. For every high owner label except ≤B_bad from §5, their B covectors f_l(y_i,−,z_i) are linearly independent. They all annihilate its original radial b_i; evaluation on actual B-arm variations modulo that radial therefore has rank j. On the actual base reduced tangent A_i the same joint evaluation rank is at least j (hence exactly j). For bad high labels do not assume any evaluation rank. The component evaluation on W_pen direct sum into (C^j)^(k+v) has rank≥j(k+v−B_bad). Restrict to ∩ker f_l in W_pen lowers image dimension at most j because those j total sums are the only constraints imposed on domain. The image then has sum-zero separately in each l, so deleting one last owner entry per l is injective on that image. Denote resulting joint scalar map Ψ=(ψ_{f_l}) into C^{j(k+v−1)}. Its image dimension≥
  j(k+v−B_bad−1).
Compose the original quotient from ∩ker f_l in V; it surjects onto the penultimate common kernel (all earlier radials annihilated by f_l), so same image rank. We will use the exact gate
  j(k+v−B_bad−1) ≥ κ_v.                         (E_j)
The gate is achieved in §8, not assumed automatically. By §4 the true main pure section spans ∩ker f_l in V, so its Ψ images span that entire image. In particular the dependent-event mark bound applies until rank κ_v.

On the generic actual p tuple, simultaneous projective joint defect stratum for every positive integer A is
  dim{([f_1],...,[f_j])∈∏P(F_l') : dim ker(Ψ|K)≥A}
       ≤ j(σ−1)−A.                             (J)
Proof: fix initial T_v actual marks as above, vary j projective f_l∈P(F_l), dimension≤j(n+σ−1). Restrict incidence to rank>r_C, final true rank charts, and ≤B_bad bad high labels (valid for generic final tuples by §§3,5). If a tuple of forms violates the initial high bound it has no eligible final marks in this incidence. For fixed eligible tuple, first n−κ_v actual added marks on common zero set choices dimension≤(n−κ_v)(S−j); restrict to penultimate chart. The actual Ψ map computed on that chart has image dimension≥κ_v (E_j), and its good pure section images span its image. Choose last κ_v actual marks: each time their Ψ image does not increase rank while existing rank<κ_v, the point lies in dependent subset of dim≤S−j−1 by §4. Sequence stratification by rank gains then gives last κ_v mark dimension≤κ_v(S−j)−A if final defect≥A (at least A nonincreases; final K independent on the rank chart). All estimates uniform, total incidence dim≤nS+j(σ−1)−A; varying initial adds T_v S. Generic fiber dimension over actual p-mark irreducible product gives (J) on nonempty generic open (constructible incidences suffice; if nondominant generic fiber empty). Finite all relevant A, high/low groups, v charts. On affine cones where each f_l≠0, dimension≤jσ−A (scaling j lines). The true joint rank condition invariant under all choices of coordinate decompositions/bases. This is the actual joint analogue of the prior no-width single-hyperplane source; the entire image dimension computation used physical B arms, not arbitrary quotient coefficient vectors.

## 7. True maximal transfer by j-fold cokernel motion

Use any actual last-basis occupancy with H' high slots of excess v_h (between 1 and fixed v_max), L'=a−H' lows each k, sum v_h=H, and literal condition
  H' ≤ floor(L'/j).                             (F_j)
All high slices fill Q, true K_h dim κ_{v_h}; low slices inject, C_l residual coker dim σ. Set U_dom=⊕K_h, C_tar=⊕C_l (these notation names not original U,C tensor factors). Physical independent owner velocity choices toward each distinct low unit slot form linear matrix space M⊂Hom(U_dom,C_tar), independent per high-low block, no independent inside-block entries. Assume all (E_j) and true rank inputs above. Then (J) holds for every j distinct low slots and each high separately, simultaneously on generic actual p marks.

Suppose maximum rank deficient, with actual positive kernel dim u0 and dual coker dim v0, u0−v0=K_tot−L'σ, K_tot=Σκ_{v_h}. On the irreducible full actual tuple×allowed motion space max rank open, low symmetry alone suffices to ensure nonzero coker projection to each identical low group generically. At least one projection nonzero, low permutations transport its open to each, finite intersection. Fix a genuine base tuple in this open and all (§6) defect opens, so fixed-base motion rank max same and coker projection conditions nonempty open. Smooth true constant rank cokernel vector bundle over motion open is irreducible. For any max-rank matrix A0, allowed variation B, kernel x and dual f, actual identity fBx=0 follows by differentiating the identically zero Schur complement at constant rank. By physical block independence f_l B_lh x_h=0 individually for all allowed velocities in that block.

Choose a generic (A0,f) in the actual dual coker bundle with f_l≠0 for every l and all finitely many joint evaluation ranks maximal on this irreducible bundle. For each j-element set I of low slots let a_I=max_h dim ker of the joint evaluation Ψ_I on true K_h at these f's; put a_min=min_I a_I. At least one nonzero kernel x_h exists in some high since u0>0; it is in every joint evaluation kernel for that same h by f_l B_lh x_h=0. Therefore all a_I≥1. Maximal-rank choice on actual bundle means nearby f remain in fixed defect≥a_I locus for a high h witnessing each a_I. By (J), for each I the projection of this evaluation image to its j f_l components has dimension≤jσ−a_I. Partition low slots into floor(L'/j) disjoint sets of size j and leftover <j. Bounding each subset by this affine cone dimension and leftovers by σ per low gives whole local f-evaluation image dimension≤
  L'σ−floor(L'/j) a_min.
No need these disjoint subsets simultaneously achieve arbitrary matrices; product dimension upper bound suffices.

Choose I0 attaining a_min. Vary every high block into every low of I0 independently via its physical owner-motion scalars. For each high, output fB in its true dual K_h^* spans dimension equal to the rank of its combined joint evaluation (transpose of concatenated actual maps), at least κ_{v_h}−a_min. Different highs output separate dual components. Thus total variation fB span dim≥K_tot−H'a_min. Differentiate actual constant-rank coker bundle identity fA0=0: δf A0=−fB, arbitrary B lifts locally, and v0 independent vertical δf directions in true cokernel. The evaluation differential into all f has rank≥v0+K_tot−H'a_min; in char0 this is at most actual local image dimension (nonzero differential minor, smooth bundle). Combine
  v0+K_tot−H'a_min ≤ L'σ−floor(L'/j)a_min,
  u0−v0=K_tot−L'σ,
  ⇒ u0≤a_min(H'−floor(L'/j))≤0 by (F_j),
contradiction. This is the exact same physical maximal-rank geometry as the independently accepted universal one- and double-occupancy sources, now using actual joint incidence and disjoint j groups. Heterogeneous high sizes do not need high permutation symmetry. Both signs follow.

Choose genuine owner velocities realizing that maximum transfer minor; actual first-order Schur leading term in original physical tangent matrix yields full expected rank at a nonzero parameter (all marks remain actual nonzero). Baseline reduced group rank H'q+L'kS, with transfer gain min(K_tot,L'σ) yields min(aq,pS); add original p a radial fibers for min(Na,p(S+a)). All coordinates and motions physical.

## 8. Exact asymptotic choices of j and high occupancies, all residues when K>1

Fix small δ=min((K−1)/4,1/8)>0. For actual mixed σ/S≥1−δ, use j=1, group excess at most 2 (ceil(H/2) high groups, all but at most one excess2). Since H<a, literal 2 ceil(H/2)≤a, (F_1) true. For v=1,2,
  κ_v/S≤2−σ/S≤1+δ.
Since k/S→K>1+δ, B_bad=o(S) for fixed j by §5, (E_1) holds eventually. Note this also follows from ordinary single/double universal-hyperplane theorem if its separate irreducibility gate checked, but here j=1 of §§2–7 gives a self-contained physical section proof.

For all remaining σ/S<1−δ take fixed integer j large with j(K−1)>1 (strict; e.g. ceil(2/(K−1))+1). Group H excess owners into H'=ceil(H/(j+1)) high slots, all but at most one excess v=j+1, last remainder positive≤j+1, others k low. Signed room gives H/a≤1−δ/2 eventually (absolute error O(1/a)), hence (j+1)H'≤H+j≤a eventually, exactly H'≤floor(L'/j). For every present v≤j+1, κ_v/S≤j+1, while j(k+v−B_bad−1)/S→jK>j+1, so (E_j) holds simultaneously. All these bounds uniform for actual floor and ceil and every mixed σ because B_bad/S≤j/(m0−j)→0 and j fixed. All actual base tangent independence and room for T_v were checked in §1 for fixed v,j. No growing-order Euclidean approximation.

Thus both actual adjacent ranks expected eventually, then all lower by deletion of genuinely independent actual tangent summands and all higher by adding points to a spanning witness. This is the stated eventual four-factor theorem, no fixed-size scans, no claim on K approaching 1, bounded a, or full arbitrary AOP.

## Source provenance and nonclaims

Uses pinned accepted min≥161 three-factor TRUE lower (AOP-ThreeFactor-MinAxis161-Integrated-Classification-Paper-DAG-20261230.md SHA256 b3e0e5aa492afc816263b8a00c7947d37a10c10f2136f25d69f39e95ac9a716d, independent audit; only floor dependency); and actual physical Schur/coker motion geometry of AOP-Unequal-NoWidth-UniversalHyperplane-CokerMotion.md and AOP-Unequal-NoWidth-DoubleOccupancy-AllRemainders-AllFixedAspectRays.md SHA256 13d521b36e2dfe1fda2a9b3998000ce1071e5e11813564890b800610610e8ffa, cp0297 commit 51e91cc56ea38a5e0f9db7f4db08914663f1bcf9. Sections 2–6 here are new joint genuine hyperplane/actual core matrix incidences, not assertions of independent generic conormal spaces from ordinary rank alone. No Lean run, no numerical-only verdict, no changes to paused H3.
