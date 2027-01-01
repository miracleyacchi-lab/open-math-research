# Ordinary multiple-new critical lower rank by actual commutator poles, shared-mode tilt and pair-cross Schur recovery

Mathematical theorem, characteristic zero ordinary Segre tangent spans. No Lean claim. Extends the single-new source AOP-OrdinaryEvenMinimumOneMoreCommutatorPole-Artifact-20270101.md (SHA256 6ad558ad3543a28c5508846898a18e5880239c0d354eaab98ce5abe4e7989e74), but the multiple-new local cross kernel is genuine and requires a separate second physical factor movement. We give its exact domain and quotient; counting the old source modes alone does not prove this result.

## Theorem (even minimum; explicit large-B gate)

Let integers h≥1, A even≥4h+2, B=4N. Put

    C0=A+B−2, C=C0+1=A+B−1, r0=AB/2,
    s=A−2, Lsel=h(A+h−3),
    Rres=ceil((A−h)/(A−4h)).

Assume N≥2 Lsel+h Rres and (r0+h)(2C0+1)≤AB C. Then actual ordinary affine tangent span at r0+h generic ordinary rank-one points in A×B×C has dimension (r0+h)(2C0+1). In particular all ordinary ranks ≤r0+h are expected (take subsets of the independent tuple). This is unconditional for the stated integer family.

For even A=2k≥6 and B>k(4k−3), the true floor critical rank is r0+h with h=(k−1)/2 if k odd, h=k/2−1 if k even (both are integers). Indeed AB C/(2C0+1)=r0+kB/(2B+4k−3); the latter fraction lies between h and h+1 under that B inequality. Then A−4h=2 or 4. Thus all even minima, for B=4N large enough to satisfy the explicit gates, have their true ordinary lower critical rank. Combined, where separately established, with the preceding ordinary even-min upper paired-slabs result (source SHA256 81eb62c575bbabd5768acc6671fcbe80eaabbfe5b16a4518787a5dd1a12558aa, B>k(4k−3)), both adjacent ranks give all ordinary ranks. No claim for arbitrary B, arbitrary offsets of C, or odd minima in this source.

Work over C. All nonzero leading minors below certify actual nearby nonzero parameters in literal factor spaces. Every simultaneous generic condition is a nonempty open in the same irreducible parameter variety, described explicitly.

## 1. Fixed old perfect actual rank configuration

Write A-space V, decompose B-space into m=B/2=2N binary groups. In each group g use A old ordinary points with A-factor x_{g,i} an eigenbasis of a regular semisimple matrix D_g, eigenvalues d_{g,i}, and actual B-factor (1,d_{g,i}) in group g. Old pure span S0 has dimension r0, direct across groups. Quotient W0=(V⊗B)/S0≅⊕_g V uses q_g(X,Y)=Y−D_g X.

Old C0-space decomposes S⊕⊕_g V_g, dim S=s, each V_g binary. Initial old last points are genuine Vandermonde marks

    z_{g,i} = s(d_{g,i}) + (1,d_{g,i})_g,
    s(d)=(d²,...,d^{A−1}).

They are a basis of Z_g=S⊕V_g in that group. Old owner (h0,i) reduced core tangent U_{h0,i} in W0 is own full V in group h0 (its actual A arm plus B arm), and the literal 2-space span{x_{h0,i},D_g x_{h0,i}} in every g≠h0 (actual B arms), direct by groups. If M_{g,h0}=[D_g,D_{h0}] invertible, all these planes genuine two-dimensional, no common eigenvectors. Then dim U=C0.

The old reduced linear map

    J: ⊕ U_{h0,i} → C0⊗W0,  (u_i)↦Σ z_i⊗u_i

is an isomorphism. Indeed in W_g, own owners supply Z_g⊗V. Modulo Z_g, each external group h0 supplies one separate V_{h0}⊗V via actual equations

    a + D_g b = u,
    D_{h0} a + D_g D_{h0} b = v,

with a,b vectors in the actual h0 eigenbasis (one coefficient pair per owner plane). This is invertible exactly if [D_g,D_{h0}] invertible. Shared radial C0⊗S0 is full. All initial J's and their later small tilts are actual inverse maps, not independent child assumptions.

Assign one primary alpha=1 and one secondary alpha=0 to the groups in each of N pairs. Choose genuine scalar old last controls λ_{g,i}=alpha_g d_{g,i}².

For any old core quotient vector q∈W0, define actual inverse-weighted transfer on C0⊗W0:

    F(ζ⊗q) = Σ_i λ_i (J^{-1}(ζ⊗q))_i.

The g component depends only on q_g∈V. For ζ=(u0,v0)∈V_{h0}, h0≠g, modulo the line of q_g or any quotient killing that line, its initial value is exactly

    (alpha_{h0}−alpha_g)[
      u0 D_{h0}² q_g
      + [D_g,D_{h0}²] M_{g,h0}^{−1}(v0 I−u0 D_{h0})q_g
    ].

Reason: solve the actual preceding equations at (u0 q_g,v0 q_g); any S-components of external last marks are canceled by true own-group components. The interpolation functional on own Z_g is alpha_g times the first S coordinate, zero on V_g, so the effective weights subtract alpha_g d_{h0,i}². This is exactly the inverse-weighted map, not a free choice of tangent entries. For v-direction the expression is, up to nonzero alpha difference,

    (D_{h0}+M_{g,h0}D_{h0}M_{g,h0}^{−1})q_g.

For ζ∈Z_g, all inverse components in W_g are own owners' scalar multiples of q_g, so its transfer is a scalar multiple of q_g. This last identity remains exact after perturbing Z_g and all other marks as long as J is invertible.

## 2. Actual h new ordinary labels: precise target and both kernels

Choose independent x_1,...,x_h∈V, span X. Choose m×h matrix t=(t_{g,j}) with all entries nonzero and column rank h (open conditions), and new B vectors y_j having actual group components (0,t_{g,j}). For the new points initially all last vectors e_new in the extra last dimension C=C0⊕<e_new>. Define actual projected core vectors

    q_{jl}=overline(x_j⊗y_l)∈W0,    (q_{jl})_g=t_{g,l} x_j.

All h² independent since X basis independent and columns t independent. The new pure span in W0 is P=span{q_{jj}}, dim h. We require X∩every external old plane =0, a generic nonempty condition for fixed full-dimension planes since h+2≤A. Then P lies in no nonzero intersection with any old U, by looking at one external group and all t_{g,j} nonzero. Thus enlargement of actual shared radial to C⊗(S0+new pure points) does not shrink old reduced owner tangent dimensions. Its old C0-side map from those U is surjective onto C0⊗(W0/P), with kernel

    K_old=J^{-1}(C0⊗P), dim h C0.

Let

    L_g = X + D_g X,

dimension 2h under conditions proved below; these are the sum of all new true B-arm images in group g. The actual new A-arm data are vectors a_j∈V producing across groups ∑_j t_{g,j} a_j. Let T⊂W0 be the true total new core tangent image:

    T = ⊕_g L_g + { (Σ_j t_{g,j} a_j)_g : a_j∈V }.

We will construct two-spaces generalized to 2h-spaces P_g^pole, denoted E_g, such that L_g∩E_g=0, H_g=L_g+E_g dim4h, and the following reserve condition holds at the zero-pole limit:

    (Σ_j t_{g,j} a_j ∈ H_g for every chosen reserve group g)
       implies every a_j∈X.                                      (RES)

In particular with L_g in place of H_g, the same implication holds at sufficiently nearby actual parameters. Once (RES) established, the true T dimension is hB+hA−h². Indeed local B arms give 2hm=hB independent dimensions; global A-arm map has hA parameters, whose intersection with the local B arms is exactly a_j∈X (h² dimensions), because ∑t a_j∈X then lies in L_g automatically. This also describes the raw kernel exactly: a_j∈X, then the B arm coefficients are determined from X⊕D_gX, with D_gX components zero. No asserted independence of arbitrary Grassmann subspaces.

For each individual new ordinary j before quotient by P, its raw A+B core arm columns have only the one usual radial duplication. To see this directly, a relation restricted to owner j forces a_j∈X by the preceding global argument. Other x_l components cannot be canceled by the single B arm in X (only x_j), since t_{g,j} nonzero and X⊕D_gX direct. Thus the relation is exactly its own radial. Furthermore the intersection of this owner's projected core tangent with P is exactly <q_{jj}>: if its A and B arms represent ∑_l c_l q_{ll}, then subtract this right-hand side, which lies in total local X⊂⊕L_g, so the global argument forces a_j∈X. Modulo X the D_g x_j arm components vanish; comparing the x_l coefficients for l≠j gives t_{g,j} a_{j,l}=c_l t_{g,l} for all g. Column rank of t implies a_{j,l}=c_l=0. No other radial is being silently removed. Thus each new reduced core tangent in W0/P has dimension C0, and their sum has dimension dim T−h=h C0−h(h−1). The new local kernel has EXACT dimension h(h−1). It is spanned by literal cross relations

    q_{jl} in owner j's B arm minus q_{jl} in owner l's A arm,
       for j≠l,

with q taken in W0/P. They are independent because all off-diagonal q_{jl} independent modulo P; examine their components in each owner copy. Call this kernel K_new. These actual relations, not merely a dimension deficit, are used for second movement.

## 3. Multiple pole directions in each pair

We construct pair parameters at ε=0 with commutator nullity exactly 2h and genuine leading transfer rank 2h in BOTH directions. For one pair, primary group p (alpha=1) take D_p=diag distinct T_i in an auxiliary V basis. Use h four-dimensional blocks, each split into 2+2, followed by (A−4h)/2 two-dimensional blocks. In each 4-block choose zero-diagonal matrix

    M0 = [ 0 U ; V0 0 ],

where U,V0 are 2×2 rank-one matrices with all entries nonzero. (V0 denotes a block matrix, not the ambient V.) In each remaining 2-block choose offdiagonal M0 entries both nonzero. Define E offdiag by E_{ij}=(M0)_{ij}/(T_j−T_i), zero diagonal, so [E,D_p]=M0. The secondary D_g=D_p+γ E at fixed sufficiently small nonzero γ gives actual regular semisimple matrices. The actual pair commutator is γ M0.

In a 4-block M0 has rank2, right kernel one line in each half (all coordinates nonzero), left cokernel one line in each half. M0 D_p maps the two kernel lines independently to the two one-dimensional image halves: for a full-support rank-one block u v^T, its kernel line k has v^T k=0 but v^T D_p k≠0 by distinct diagonal entries. Thus on all singular blocks M0 D_p maps its 2h-dimensional kernel isomorphically onto the 2h-dimensional sum P0 of these singular-block images. Reverse M0 D_g on the same kernel is also an isomorphism to P0 for sufficiently small γ by continuity from γ=0; block support unchanged. Outside these blocks M0 invertible and no kernel. There is no shared A eigenbasis: both matrices have actual distinct eigenbases, and no common eigenvector since every coordinate column of E has nonzero offdiagonal entries.

Choose perturbation K blockwise (same 2+2 offdiagonal structure inside each 4-block) so [K,D_p] lifts both deficient rank-one 2×2 cross blocks to invertible for ε≠0: choose one suitable nonzero entry per rank-one block, since nonzero minors and distinct diagonal entries. Then D_g(ε)=D_g+εK. Each rank-one inverse has a simple pole, giving total leading inverse an isomorphism from the commutator cokernel to kernel (rank2h). Reverse inverse is negative of same. The rest finite. This is just explicit 2×2 determinant with simple zero, not an unproved high-nullity Schur assertion.

The leading output from [D_g,D_p²] on kernel is M D_p|ker and from [D_p,D_g²] is −M D_g|ker, both isomorphisms onto P0 on singular blocks (M=γ M0 at ε=0). Accordingly E_g=E_p=P0 in this pair's auxiliary actual basis. For the input 2h components of V_p⊗P, or V_g⊗P respectively, leading source coker evaluations are those of X and D_p X or D_g X modulo im M0, with the nonzero t_{g,j} or t_{p,j} multiplying each j pair. Both evaluation maps have rank2h on commutator coker if

    (X + D_p X) projected to coker M0 has rank2h,
    (X + D_g X) projected to coker M0 has rank2h.

These are nonempty opens: choose x_j supported on the j-th 4-block, with one nonzero coordinate in each half. Left coker functional of each half has both coordinates nonzero; their 2×2 values on x_j,D_p x_j determinant nonzero since the two chosen T values distinct. Blocks independent. Reverse remains full for small γ. This also proves X⊕D_gX, X⊕D_pX dimension2h and disjoint from P0 (coker projection injective; P0⊂im M0). Thus H_g=L_g+E_g and H_p analogously dim4h, include X. Independent actual common pair rotation gives the same nonempty conditions for a fixed arbitrary independent x_1,...,x_h, or treat X columns as free variable and intersect opens.

At ε small but nonzero each actual J isomorphism once off-pair commutators also invertible. For fixed regular semisimple spectra, invertibility of a commutator between separately rotated pairs is nonempty open: conjugate the second diagonal near diagonal by I+δK whose commutator leading term with first diagonal is a weighted derangement (all necessary eigenvalue differences nonzero), making determinant nonzero. Thus all off-pair commutators invertible at ε=0 by finite open intersection. Within pairs no common eigenvector even at zero as noted, hence every external plane actual 2-dimensional. All these conditions are on the same irreducible parameter family: independent pairs with distinct primary diagonal entries, full-support rank-one factors U,V0, remaining offdiagonal parameters, small-nonzero γ as a free parameter with the relevant minors nonzero, arbitrary independent GL conjugating each pair, shared X free full-rank matrix, coefficient matrix t free. Regular semisimple and all stated rank conditions are algebraic opens (eigenvectors only used to express actual spans; one may choose their individual analytic eigenbases later). The exhibited small nonzero γ witnesses nonempty rank opens. No source conditions for a different generic tuple are conflated.

For a fixed pair, its leading actual transfer from private source V_p⊗P to group g is isomorphism onto E_g and vice versa, by the pole computations and coker map, multiplying each source j by the nonzero group scalar t_{g,j}. Every off-pair contribution remains finite as ε→0. Thus after multiplying private source columns by ε, their combined lead image is exactly direct sum ⊕_g E_g, independent before quotient. It remains to guarantee reserve and shared/cross quotient independence.

## 4. Reserve group condition on the same actual geometry

Partition available pairs into Lsel selected secondary groups (one pair each), Lsel distinct probe primary groups (one other pair each), and h Rres reserve groups in their own distinct pairs (one group each). These sets fit N by hypothesis. All other pairs may be arbitrary. Labels and controls keep exactly one alpha0, alpha1 per pair.

For each j=1,...,h choose Rres of the reserve groups. At a test specialization let their coefficient rows t_g=e_j^T. This is for a rank-open witness only; ultimately all entries nonzero. For each of these groups, actual H_g/X is a 3h-space in V/X of dimension A−h. It can be moved by any GL(V/X) via independent actual pair conjugation fixing X pointwise (all pair pole and disjointness conditions persist, and all x_j fixed). Thus choose Rres of them whose common intersection in V/X is zero: codimension A−4h, and Rres(A−4h)≥A−h gives a coordinate/general-position witness. Consequently (RES) holds at this allowed t specialization for all j; it is the injectivity rank condition on the genuine map ⊕_j V/X→⊕_{reserve g} V/H_g, (a_j)↦(Σ_j t_{g,j} a_j mod H_g). This is well-defined since X⊂H_g. It is a nonempty algebraic open on actual data, hence intersects nonzero t entries and full column rank, and all prior nonempty opens. At the final simultaneous choices, (RES) holds at ε=0; for nearby ε the corresponding weaker condition with just L_g follows by retaining the nonzero augmented true T-column minor, as used in §2.

In particular the limiting private images ⊕ E_g are independent modulo true T: if some such vector lies in T, then the common A-arm parameters satisfy RES, hence are in X and all their images are already in local L_g. Since E_g∩L_g=0, the vector vanishes. This simultaneously checks the real core tangent dimension, not an arbitrary quotient assumption.

## 5. Each selected group has one genuine off-pair rank-one probe, sufficient jointly for diagonal and cross modes

For one selected secondary group g choose its own separate primary probe group p (alpha difference 1). We will use only the v-coordinate in V_p; no movement on that probe's own labels in this step. Its actual no-tilt transfer on any q_g∈X is G_{g,p}q_g, where

    G_{g,p}=D_p + M_{g,p} D_p M_{g,p}^{−1}.

In the D_g eigenbasis take a test primary matrix near an arbitrary diagonal T: D_p=T+δK with [D_g,K]=Pperm, a derangement permutation having only odd cycles. Since A even≥6, 3 and A−3 are permissible odd cycles. The prescribed K offdiag entries exist by distinct spectrum. M=δPperm is invertible for δ≠0. Then G tends to diag(T+Pperm T Pperm^{-1}). As the diagonal entries vary, this diagonal output may be any vector of diagonal entries since I+odd-cycle permutation invertible. Distinct T eigenvalues required for the actual primary can be achieved arbitrarily close, since distinct locus dense. Thus this actual off-pair transfer on X can approach any coordinate projection e_i e_i^* in the D_g eigenbasis. This is a witness of nonempty rank opens, not a claim arbitrary G is allowed.

We need the projection to R_g=V/H_g (dimension A−4h>0) of one eigenbasis vector e_i nonzero and its coordinate restriction r=e_i^*|X nonzero. Existence on a nonempty open: H_g proper, hence some basis vector escapes; the nonzero restrictions hold generically on X for each fixed eigenbasis row (compatible with the other nonempty X rank opens), and select an escaping index on a local eigenbasis chart. More concretely start at any valid pair and perturb X generically so at least one escaping e_i remains escaping and every coordinate restriction nonzero. Once such a pair chosen with X fixed, conjugating that pair by actual G preserving X setwise and inducing any GL(X) sends e_i to G e_i still outside H_g and transforms r to r∘(G|X)^{-1}. Thus this nonzero row can be prescribed arbitrarily on the fixed basis x_j (including a coordinate row) while keeping pair conditions. Its corresponding primary probe matrix may be freely chosen, since any regular semisimple matrix is an allowed primary with a partner subsequently set by the block construction. Our test off-pair transfer can therefore have limit in R_g given by

    q ↦ (nonzero [e_i]) r(q),    q∈X,

with any chosen nonzero row r on the shared X. Arbitrarily near actual δ≠0 choices retain any desired jointly witnessed rank. The selected pair and probe pair are distinct and disjoint from all other such choices, so the witnesses can be made independently for each g.

We now describe one nonempty open rank test in this exact data. Fix a basis (s_0,...,s_{s−1}) of S with dual φ_a. Choose distinct scalars ν_j and set w_j=ν_j s_0 (these are eventual actual new last-factor velocities). The shared source basis consists of s_a⊗q_{jj}, a=0..s−1,j=1..h. The extra cross source test vectors are (w_j−w_l)⊗q_{jl}, j≠l. They will be the exact K_new derivatives later; here test their inverse-weighted images simultaneously.

Assign Lsel=h²+h(s−1) selected groups:
* for φ_0, h² groups indexed (j,l), all ordered pairs including diagonal;
* for each a>0, h groups indexed j.

For each group's selected tilt map choose Htilt_g:S→V_p to be φ_a(s) times the v-coordinate vector in its dedicated probe group. At initial no-tilt data the map of §6 recovering shared/cross modes will have derivative modulo H_g given by −G_{g,p} applied to the relevant q_g times φ_a. For the rank-open witness choose the row r in this g equal to x_j-coordinate row (using the actual conjugation above), and t_g=e_l^T for the (j,l) φ0 group; for a>0 group j use t_g=e_j^T. This allowed test has some zero t entries, but only for demonstrating the nonempty rank condition, not in the final pole data.

Indeed (q_{jl})_g=t_{g,l} x_j. In the limiting rank-one probe specialization, the (j,l) φ0 group's nonzero output mode evaluates exactly matrix-unit coefficient (j,l): on diagonals the old shared source s0⊗q_jj, on offdiagonals the cross source test vector with nonzero factor ν_j−ν_l. The other φ groups evaluate exactly their diagonal source coefficient. Consequently the combined map

    (shared h s coefficients, cross h(h−1) coefficients)
        → ⊕_{selected g} R_g

has full column rank Lsel. This conclusion is a literal row evaluation basis from actual factor data; no arbitrary matrix-space rank substitution. The eigenbasis-row specialization and t choices can be independently selected in each group because their pairs and probe pairs are all disjoint, and X common fixed. For each dedicated probe take small nonzero δ and distinct eigenvalues so rank remains by the displayed nonzero limiting minor. Each rank test uses only its own off-pair denominator [D_g,D_p], invertible at such witness. Rank modulo H_g can equivalently be written as rank after appending local bases for H_g, so is an algebraic open on the same paired parameter family (rational in invertible commutators). Thus it intersects the reserve condition, all further off-pair invertibilities, actual nonzero t, X-external-plane avoidance, regular semisimple, pole disjointness and coker rank conditions. This is the required SINGLE actual parameter choice. No intersection across incompatible chosen matrices is presumed.

## 6. Actual shared tilt and simultaneous old-source / cross transfer minor

Fix the common pair/core/t parameters at ε=0 just established, then choose each pair's block perturbation K giving simultaneous 2h simple poles. At nearby nonzero ε every pair and off-pair commutator invertible and actual old J iso. The off-pair probes vary continuously and converge to their chosen injective rank data after local quotient.

For the Lsel selected groups only, change actual old last marks to

    z_{g,i}(tau)=z_{g,i}+tau Htilt_g(s(d_{g,i})),

with all other old marks, all core factors, lambda control scalars fixed. For each fixed nonzero ε, J(tau) remains invertible near tau=0. Define F(tau) using the actual inverse as before; no need to assume the explicit no-tilt block decomposition after tilt.

For ζ=s'∈S, the selected group's own span contains s'+tau Htilt_g(s'). For every core q whose component q_g lies in L_g (all q_{jl} do), the genuine own-only inverse property of §1 gives the exact identity in V/L_g:

    F_g(tau)(s'⊗q) = −tau F_g(tau)(Htilt_g(s')⊗q).

For unselected groups S still in own span, so F_g(tau)(s'⊗q)=0 modulo L_g identically. This also holds for s'=w_j−w_l. Hence the tau-derivative columns for every shared old source and all cross source tests are exactly the joint maps of §5 (before projection to H_g), supported modulo local L only in selected groups. Since probes are off-pair, their derivative has a finite ε limit.

Consider the combined columns: private old source basis of ⊕ V_g⊗P weighted by ε, and shared old source plus cross source test tau derivatives at tau=0, all modulo true T(ε). Their ε→0 limits have private images all E_g and shared/cross supported only in selected groups, injecting into ⊕ R_g by §5. If a linear relation of these limits lies in T(0), inspect reserve groups, where derivative contributes zero modulo L_g; then the A-arm parameters satisfy (RES), hence already in X and their tuple in local L. Inspect selected groups modulo H_g next, forcing every shared/cross coefficient zero. Remaining E_g independent modulo L_g force all private coefficients zero. Thus the combined limit minor is nonzero modulo the true target.

This argument is literal on ⊕ V: append local B-arm basis x_j,D_g x_j (per g) and A-arm common columns using any fixed complement basis of X for each j, with group weights t_gj. At ε=0 those actual T-columns independent by reserve, and all combined transfer columns independent with them. They vary continuously, after scaling the private columns by ε and taking the exact derivative columns as described. Choose one small nonzero ε so this nonzero rank persists, all source and core-open conditions hold, and old J iso. Now choose one nearby nonzero tau: private columns F(tau) tend to F(0), and shared/cross columns divided by tau converge modulo fixed L_g to their exact derivatives. Appending the fixed actual T basis, rank persists. In conclusion, in this SAME actual core and old last tuple, the combined map

    F(tau) applied to all C0⊗P and the h(h−1) test vectors
        (w_j−w_l)⊗q_{jl} (j≠l)

is injective modulo T. In particular F(tau)|C0⊗P injective. The extra test images are jointly independent modulo T plus those old source images. We have not yet moved the new points' last labels; that final rank step follows now.

## 7. Two actual final motions and exact Schur consumption of K_new

Fix the preceding ε,tau actual choices. First move the OLD ordinary last marks by z_i→z_i+σ λ_i e_new, σ any nonzero scalar. All core marks and all new ordinary last marks e_new fixed. Shared radial C⊗(S0+new pure span) fixed. In the reduced matrix quotient by that radial, the old C0 block is surjective with kernel K_old=J^{-1}(C0⊗P). The old e_new block on K_old is exactly σF|C0⊗P modulo P. The true new owner core tangents supply T/P in e_new. By §6 the old kernel map is injective modulo T. Therefore the reduced matrix has exactly the residual kernel K_new among the new owner copies (no old components): any kernel vector's old part lies in K_old by the upper C0 block, and lower block injection modulo T first kills it; remaining new kernel exactly the true local pair-cross relations already proved.

Now move ONLY the new last-factor marks genuinely by

    z_new,j(ρ)=e_new+ρ w_j,   w_j=ν_j s_0, ν_j distinct.

All old marks including their σ movement unchanged; shared radial still fixed since core marks fixed. For the exact kernel vector indexed (j,l), representing q_{jl} from owner j's B arm minus the same q_{jl} from owner l's A arm, the derivative into the C0 block is (w_j−w_l)⊗q_{jl} modulo P, and derivative into e_new block zero. To compute its true quotient by the matrix image at ρ=0, subtract the OLD-domain preimage J^{-1}((w_j−w_l)⊗q_{jl}) taken before quotient P, which indeed cancels its C0 derivative. Its accompanying e_new block is σF of that precise vector. Changing the lift/preimage changes it only by the old source kernel image, already quotiented. Thus the true first-order map of K_new to the actual cokernel is represented exactly by

    −σ F((w_j−w_l)⊗q_{jl})   modulo T+F(C0⊗P).

These classes independent by the joint §6 proof. This is the genuine secondary physical motion and exact Schur consumption, not merely multiplied rank counts. The finite matrix first-order rank lemma applies: if a polynomial matrix A(ρ) has central rank r, choose pivot invertible at zero and eliminate its rows/cols rationally; the remaining Schur block zero at zero has first differential precisely the derivative restricted to central kernel modulo image. An injective such differential gives a nonzero leading minor of size number of kernel columns, hence full column rank at nearby nonzero ρ. Applied here all h(h−1) true remaining source relations removed simultaneously.

Shared radial dimension C(r0+h); each old/new reduced core tangent dimension C0 and the total reduced map now injective. Hence actual ordinary affine tangent dimension (r0+h)(C+C0)=(r0+h)(2C0+1), exactly expected. Every rank asserted arises at literal nonzero choices of ε,tau,σ,ρ in the same factor parameter tuple; rank-open yields generic result. No remaining local deficiency is counted as closed without this final motion.

## 8. Scope and supplemental exact algebraic replay

The proof gives only the stated even A family and exact lower rank. It does not claim arbitrary B or other growing offsets; nor a general all-order AOP theorem. The integer guard makes subcritical target explicit. If a subsequent odd-A or altered group-width construction differs, its commutator cokernel, actual external planes, reserve and local cross kernels must be proved separately.

A supplemental finite replay below uses small A=10,h=2,B=36 (below the conservative sufficient N gate), random literal eigenbases, pure binary B groups, genuine old last tilts, actual controls and two new pure core labels, and evaluates the exact large-order reduced blocks and cross transfer. This is a separate finite witness in the same actual geometry, not a computational proof of the infinite family. The exact ranks and exit code are reported with the fixed script.

```python
import numpy as np
P=1009
rng=np.random.default_rng(240102)
A,h,B=10,2,36; m=B//2; C0=A+B-2; S=A-2
def rr(M):
    X=np.array(M,dtype=np.int64,copy=True)%P
    n,m=X.shape; piv=[]; j=0
    for k in range(m):
        ids=np.flatnonzero(X[j:,k])
        if not len(ids): continue
        i=j+int(ids[0]); X[[i,j]]=X[[j,i]]
        X[j]=X[j]*pow(int(X[j,k]),-1,P)%P
        f=X[:,k].copy(); f[j]=0
        X=(X-f[:,None]*X[j][None,:])%P
        piv.append(k); j+=1
        if j==n: break
    return X,piv
def inv(M):
    n=len(M); X,p=rr(np.concatenate([M,np.eye(n,dtype=np.int64)],axis=1))
    assert p[:n]==list(range(n))
    return X[:,n:]
basis=[]; eig=[]; D=[]
for g in range(m):
    X=rng.integers(0,P,(A,A)); Xi=inv(X)
    t=rng.choice(np.arange(1,P),A,replace=False)
    basis.append(X); eig.append(t); D.append((X*t[None,:])@Xi%P)
Xnew=rng.integers(0,P,(A,h))
Tcoef=rng.integers(1,P,(m,h))
assert len(rr(Xnew)[1])==h and len(rr(Tcoef)[1])==h
I=np.eye(C0,dtype=np.int64)
Z=[]; lam=[]
for g in range(m):
    z=[]; l=[]
    L=rng.integers(0,P,(C0,S))
    L[:S]=0;L[S+2*g:S+2*g+2]=0
    for t in eig[g]:
        t=int(t); s=np.array([pow(t,j,P) for j in range(2,A)],dtype=np.int64)
        v=np.zeros(C0,dtype=np.int64);v[:S]=s
        v[S+2*g]=1;v[S+2*g+1]=t
        v=(v+L@s)%P
        z.append(v);l.append((g%2)*t*t%P)
    Z.append(z);lam.append(l)
F=[]; oldrank=[]
cross=[(j,l) for j in range(h) for l in range(h) if j!=l]
for g in range(m):
    J=[];Q=[]
    assert len(rr(np.concatenate([Xnew,D[g]@Xnew%P],axis=1))[1])==2*h
    for v in range(m):
        for i in range(A):
            if v==g:
                us=np.eye(A,dtype=np.int64).T
            else:
                u=basis[v][:,i];us=[u,D[g]@u%P]
                assert len(rr(np.concatenate([Xnew,np.array(us).T],axis=1))[1])==h+2
            for u in us:
                J.append(np.kron(Z[v][i],u)%P)
                Q.append(lam[v][i]*u%P)
    J=np.array(J,dtype=np.int64).T;Q=np.array(Q,dtype=np.int64).T
    rhs=[]
    for j in range(h):
        for z in I:
            rhs.append(np.kron(z,Tcoef[g,j]*Xnew[:,j])%P)
    for j,l in cross:
        rhs.append(np.kron((j-l)*I[0],Tcoef[g,l]*Xnew[:,j])%P)
    RHS=np.array(rhs,dtype=np.int64).T
    X,p=rr(np.concatenate([J,RHS],axis=1))
    assert p[:len(J)]==list(range(len(J)))
    oldrank.append(len(J))
    F.append(Q@X[:,len(J):]%P)
T=[]
for g in range(m):
    for j in range(h):
        for u in (Xnew[:,j],D[g]@Xnew[:,j]%P):
            w=np.zeros((m,A),dtype=np.int64);w[g]=u
            T.append(w.reshape(-1))
for j in range(h):
    for u in np.eye(A,dtype=np.int64):
        T.append(np.concatenate([int(Tcoef[g,j])*u for g in range(m)])%P)
T=np.array(T,dtype=np.int64).T
F=np.concatenate(F,axis=0)
rt=len(rr(T)[1]); rf=len(rr(np.concatenate([T,F[:,:h*C0]],axis=1))[1]);rall=len(rr(np.concatenate([T,F],axis=1))[1])
print("A,h,B,C0",A,h,B,C0,"prime",P,"seed",240102)
print("old J local ranks",oldrank)
print("new true core tangent rank",rt,"expected",h*(A+B-h))
print("old source gain",rf-rt,"expected",h*C0)
print("new pair-cross gain",rall-rf,"expected",h*(h-1))
assert rt==h*(A+B-h) and rf-rt==h*C0 and rall-rf==h*(h-1)
C=C0+1;r=A*B//2+h
print("ordinary floor",r,"ambient",A*B*C,"raw",r*(A+B+C-2))
assert A*B*C//(A+B+C-2)==r
print("PASS")
```

Actual execution exit code 0:

```
A,h,B,C0 10 2 36 44 prime 1009 seed 240102
old J local ranks [440, 440, 440, 440, 440, 440, 440, 440, 440, 440, 440, 440, 440, 440, 440, 440, 440, 440]
new true core tangent rank 88 expected 88
old source gain 88 expected 88
new pair-cross gain 2 expected 2
ordinary floor 182 ambient 16200 raw 16198
PASS
```
