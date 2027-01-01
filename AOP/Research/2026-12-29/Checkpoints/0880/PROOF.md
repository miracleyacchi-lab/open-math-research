# Marked width-one bridge and exact physical bilateral Schur visibility

PAPER note for the fixed-format small mixed-loss dispatcher. Establishes width-one true marked child ranks in a broad ordinary-core scope, then derives the exact bilateral actual label-movement Schur map, finite rank-one higher-order test, sufficient cubic visibility and an invariant no-repair criterion. This does not establish the visibility conditions in every prescribed format (known defective cases prohibit such a claim); it is an exact physical criterion, not an arbitrary-matrix perturbation. No Lean/H3 change.

## 1. Actual width-one marked child and coordinate-width sufficient gate

Use the fixed-format dispatcher notation: split factor d, other-factor core Segre Y with ambient P and affine tangent dim G+1. Take r≤P genuine generic labeled pure core marks p_i and S=span p_i, H=P−r. Pure tensors span P, so dim S=r at a nonempty actual rank open. If H≥G, then each U_i=(T_aff,p_i+S)/S has dimension G generically: fix its own pure mark, own tangent has dimension G+1, and r−1 other independent-variable pure marks project independently modulo that tangent since r−1≤P−G−1. Pure products span the quotient, so such nonempty opens and S-rank open intersect, for EVERY label.

For one child of width1, owning k of the r actual marks, the true quotient child map is Σ_{i own} U_i into W/S (all r radial labels contribute S). If the core ordinary tangent span at k generic actual own marks has rank min(P,k(G+1)), then adding the other r−k independently varying pure radials gives exact actual rank
    dim(T_own+S)=min(P,k(G+1)+r−k)=min(P,kG+r),
because at each step a true generic pure radial adds one dimension until the ambient is full. Hence marked width1 quotient rank = min(H,kG). This does not assume an external theorem on width-one as a nontrivial geometric factor.

In particular for an underfull width1 child, kG≤H implies k(G+1)≤H+k≤P since k≤r. Therefore an accepted ordinary core LOWER theorem at floor(P/(G+1)) alone suffices by deletion, followed by the actual extra radial additions. For an overfull width1 child use ordinary maximal core rank at k if known; even lower-only suffices if
    r+G min(k,floor(P/(G+1))) ≥ P
by using that many own independent core tangents and adding the remaining labeled pure radials (unused own pure radials included). All these are simultaneous generic-probe rank opens on the SAME actual labeled tuple, not incompatible different assignments.

More generally an actual marked child of physical width u can assign its k owners to u coordinate labels, and then each coordinate slice has its specified width-one marked rank with the same common S. If k≤u floor(H/G), distribute owners so each slice is underfull; every slice ordinary own lower count fits as above, yields actual entire child injective. If k≥u ceil(H/G), distribute at least ceil(H/G) to each slice; when each such width-one marked span is full by the previous conditions, entire actual child onto. This is a broad same-sign marked-child gate using a genuine lower core theorem (upper only when needed), not an implication for the residual mixed layer. Uniform dimensions of sums of U_i alone do NOT guarantee the mixed higher-width marked map; e.g. three planes in a three-space can have all pair sums full while sharing a common line, causing a 2-width tensor dependency. The remaining actual mixed local rank and visibility questions must be proved separately.

The width-one argument is for the ordinary binary split's common radial family S (own marks and foreign split-axis radials). General recursively marked children containing additional different-axis auxiliary tangent families require their actual rank analysis; no silent conversion of those auxiliary families to pure radials.

## 2. Physical bidirectional motion and exact quotient blocks

Use CP0806 true common-core quotient model at fixed actual core labels and split-axis marks (its one-sided criterion). Let Wbar=W/S, physical split C_d=C_R⊕C_D, receiver group and donor group ordinary owners. Domains
    E_R=⊕_{i in receiver} U_i, E_D=⊕_{l in donor} U_l.
Assume true receiver J_R:E_R→T_R=C_R⊗Wbar injective, true donor J_D:E_D→T_D=C_D⊗Wbar onto. Put I_R=im J_R, Q=T_R/I_R with quotient π, K=ker J_D. These are exact actual local marked maps with each physical original split mark; not abstract assigned rank defects. The actual local hypotheses are the ones of the fixed-format dispatcher. If they fail, the arithmetic dimensions of K,Q need not hold and this theorem's hypotheses are not fulfilled.

For every donor owner l choose independent actual receiver-factor vector w_l∈C_R; define
    B:E_D→T_R, B((z_l))=Σ_l w_l⊗z_l.
For every receiver owner i likewise choose independent actual donor-factor vector c_i∈C_D; define
    C:E_R→T_D, C((y_i))=Σ_i c_i⊗y_i.
These B,C are precisely physical mark displacement maps, with EACH coefficient in the appropriate actual label vector independently chosen. No assumption of arbitrary independent entries in them. Move each donor split mark from a_l∈C_D to a_l+t w_l and each receiver split mark from b_i∈C_R to b_i+s c_i with independent scalars t,s. Original components remain nonzero. Every actual pure core label stays fixed, so the full split-axis radial fibers C_d⊗S remain fixed. After quotient the exact actual combined tangent column map is
    J(t,s) = [ J_R   t B
                s C   J_D ].
This follows directly from each actual own derivative z_i⊗split mark; there are no hidden derivative terms because the core is unchanged. It is the physical polynomial family itself, not just formal arbitrary perturbation of ranks.

Choose any right inverse L:T_D→E_D of onto J_D, so E_D=L(T_D)⊕K. Choose any linear projection P:T_R→I_R along a complement representing Q. Identify I_R with E_R by injective J_R. Define the actual induced maps
    A_B=J_R^{-1} P B L : T_D→E_R,
    Y_B=J_R^{-1} P B|K : K→E_R,
    F_B=π B L : T_D→Q,
    D_B=π B|K : K→Q.
In the indicated bases, rows (E_R,T_D,Q) and columns (E_R,T_D,K), the exact quotient matrix is
    [ I    t A_B    t Y_B
      s C  I        0
      0    t F_B    t D_B ].
The top-left pivot block invertible at s=t=0 stays invertible as rational family near origin. Solving its two row equations gives the EXACT Schur map on K into Q:
    S(t,s)=t D_B + t² s F_B C (I−t s A_B C)^{-1} Y_B.
Indeed for a pivot equation with right hand side (tY_B z,0), the second pivot variable is −s C times first, and first is (I−ts A_B C)^−1 tY_B z, giving the displayed plus cubic term after Schur subtraction. Actual quotient rank equals dim(E_R)+dim(T_D)+rank S(t,s) wherever pivot invertible. Adding the fixed d·r radial fiber gives actual entire tangent rank. This identity needs no choice of special basis to manufacture new physical parameters; B,C remain precisely the real owner labels defined above.

## 3. One-way failure, finite exact bilateral rank-one test, cubic criterion

Assume now primary one-way visibility fails at these fixed actual labels, meaning D_B=0 for ALL actual B. Equivalently K lies in the componentwise invisible subspace of the fixed-format dispatcher. Then B(K)⊂I_R, so Y_B=J_R^{-1} B|K without projecting. Moreover πB factors uniquely through J_D (since kills K), and F_B is this factor, independent of chosen right inverse. The remaining true Schur map is
    S(t,s)=t²s Σ_{m≥0}(ts)^m F_B C (A_B C)^m Y_B .
This converges formally/locally or is the exact rational inverse above. For each fixed actual B,C, by Cayley–Hamilton on the finite E_R space, S is identically zero iff all displayed coefficient maps vanish for 0≤m<dim E_R. (If E_R=0 the transfer condition is interpreted directly, no inverse power step.) Thus at minimum mixed repair j=1, the exact bilateral recovery criterion is existence of physical B,C and some m in that finite interval with a nonzero actual recorded map. A nonzero coefficient gives nonzero rational Schur map and hence one rank gain for actual sufficiently general s,t. If every such coefficient vanishes for all actual B,C, all minors beyond central rank vanish on a nonempty neighborhood of this physical displacement family and thus identically polynomially; no rank gain even at special pivot-degenerate parameters of the SAME family. For j≥2 the full rank of S (rational minors) must be checked; mere output/row span of this nonlinear higher-order family is not the rank-one-linear-space criterion. No unsupported generic matrix claim.

A useful exact CUBIC sufficient criterion is:
    actual B_1,B_2,C with B_2|K=0 and F_(B_2) C Y_(B_1) nonzero.
Then for physical B=B_1+λ B_2, Y_B=Y_(B_1), and cubic coefficient
    F_B C Y_B = F_(B_1) C Y_(B_1) + λ F_(B_2) C Y_(B_1)
is a nonzero polynomial in λ. A suitable common actual B therefore gives a nonzero t²s coefficient, recovering j=1 (or at least one dimension generally). An owner whose projection P_l K=0 is a possible source of such a B_2 (move only that owner), provided its factor F_(B_2) is actually visible on the indicated donor lift. Another explicit B_2 comes from any linear map L0:C_D→C_R by choosing w_l=L0(a_l), where a_l are original donor split marks. This is actual uniform cross-factor shear and
    B_2=(L0⊗id)J_D, B_2|K=0, F_(B_2)=π(L0⊗id).
Consequently suppose some B_1 and z∈K has receiver decomposition y=Y_(B_1) z with some actual receiver owner component y_i∉Z_R, where
    Z_R={z0∈Wbar: C_R⊗z0⊂I_R}.
Choose receiver motion C concentrated on owner i with actual c_i≠0. There is w∈C_R with π(w⊗y_i)≠0 by y_i not invisible. Choose L0 sending c_i to w. Then F_(B_2) C Y_(B_1) z=π(w⊗y_i)≠0. This is a true physical sufficient higher-order motion condition, not arbitrary cubic entries. It does not assert that such decomposition exists generically.

## 4. Differential constraints when primary failure persists GENERICALLY

The last condition can indeed fail for a structural reason. We record exact consequences of generic primary invisibility, to distinguish a true missing invariant from an unlucky single base point.

First hold core labels and donor marks fixed, and suppose EVERY physical B has π_Q B|K=0 throughout a nonempty Zariski open of receiver mark vectors (with J_R injective). For fixed B,z, the equation J_R y=Bz has its unique solution y rational/analytic on the receiver-rank-open chart. Vary a single actual receiver mark b_i by arbitrary derivative δ∈C_R. Differentiating the exact identity at any generic point gives
    J_R ẏ + δ⊗y_i=0.
Thus π_Q(δ⊗y_i)=0 for ALL δ, so y_i∈Z_R. This uses actual mark variation within the receiver child, not arbitrary matrix perturbation. Consequently the explicit shear B_2 recovery of §3 cannot help under this stable primary obstruction; one must investigate whether receiver invisible components can be sent through donor target lifts into different visibility directions.

Second hold core labels and receiver marks fixed, and suppose EVERY physical B has π B|K=0 throughout a nonempty Zariski open of donor mark vectors (J_D onto). The factor F_B is then unique with F_B J_D=π B. Take B fixed through donor variations (its actual chosen receiver displacement vectors w_l fixed, independent of donor's original a_l). On a pivot chart F_B rational/analytic. Vary one actual donor mark a_l by c∈C_D. Differentiate
    ẊF_B J_D + F_B ẊJ_D=0.
On z∈K this yields F_B(c⊗z_l)=0 for each c, each actual owner-component z_l in P_l K. Hence
    F_B annihilates C_D⊗Z_D,  Z_D=Σ_l P_l K.
This stable invisibility constraint is stronger than only D_B=0 at one fixed base tuple. It does NOT by itself prove no higher-order recovery, since decomposing B(K) in receiver owner components may leave Z_D, and subsequent donor lifts may leave the invisible component space. It also does not prove stable primary failure exists for any particular generic format. Both differential constraints are justified over C and only when the asserted open failure and local ranks truly persist (not from a finite rank experiment).

## 5. Actual invariant-space bilateral NO-RECOVERY sufficient criterion

At a fixed actual tuple define componentwise invisible domains
    E_Dinv=⊕_{l donor}(U_l∩Z_R),
    E_Rinv=⊕_{i receiver}(U_i∩Z_R).
Assume the three exact subspace properties
    K⊂E_Dinv,
    J_D(E_Dinv)=C_D⊗Z_R,
    J_R(E_Rinv)=C_R⊗Z_R.
These are stronger than the mere measured zero first-order map, and can be checked on actual subspaces. The first is exactly all-B primary invisibility: every individual arbitrary w_l⊗z_l maps inside I_R. Since J_D is onto and its restriction above maps E_Dinv ONTO C_D⊗Z_R, choose right inverse L preserving invisibility on that target subspace (choose preimages in E_Dinv for its basis, extend right inverse over complement). J_R injective and equality above ensures its inverse on C_R⊗Z_R lands in E_Rinv.

Now EVERY actual B maps E_Dinv to C_R⊗Z_R and EVERY C maps E_Rinv to C_D⊗Z_R by their physical owner-coordinate formulas. Hence Y_B(K)⊂E_Rinv, A_B C preserves E_Rinv (C into D-target invisible, L into E_Dinv, B into R-target invisible, P identity there, J_R inverse into E_Rinv) and F_B C kills E_Rinv. ALL Schur Taylor coefficients vanish, for all actual B,C. Thus the entire bilateral movement family has no rank improvement at these fixed actual core labels/central split marks. This is an actual invariant-space obstruction, not an assertion that the original full tensor format is defective (different partitions, core choices, nonlinear core motions etc may still succeed). In width1 receiver, Z_R=Σ_receiver U_i, so E_Rinv=E_R and its displayed equality automatic; whether the donor invisible-domain map is onto remains a real geometric condition to investigate.

More generally a sufficient obstruction can be computed by linear closure: fix bases of the physical B and C displacement spaces. Let E_* be the smallest subspace of E_R containing every Y_B K and invariant under every A_B C (it suffices to use basis pairs and take spans repeatedly, dimension stabilizes in ≤dim E_R steps). If every F_B C kills E_*, all Taylor terms vanish identically. Conversely a nonzero output on some noncommutative word in that closure does NOT by itself prove recovery, because the rational Schur coefficients repeat the SAME B,C and polynomial cancellations may occur; one must check the actual finite coefficient criterion above. This explicitly avoids extrapolating rank-space/noncommutative rank from arbitrary matrices.

## 6. Scope and next actual obligations

The small-loss dispatcher supplies at most n−2 needed repair dimension conditional on true marked child ranks; width1 lower cases are now exactly reduced to ordinary core lower data, and coordinate-width population gates are rigorous. The bilateral physical theorem precisely identifies real higher-order candidate terms and invariant failure conditions rather than assuming unrestricted matrices; cubic visibility or finite Taylor minors can prove recovery when certified. The remaining general geometric problem is to prove marked mixed local ranks outside coordinate population gates, and to establish first-order or actual higher-order visibility from the pure-core geometry (or produce alternative viable partitions). None of these sufficient tests is asserted to hold for every prescribed format. In particular j≥3 output and row spans can be large yet the family rank-deficient; generic skew 3×3 behavior cannot simply be dismissed for a general linear family. The true specific owner-projection structure would need further proof to exclude it. No universal AOP finish, no Lean certification, no tensor witness claimed for the bilateral cubic criterion itself.

The exact Schur identities above are closed-form linear algebra FOR THE ACTUAL physical quotient family, with every symbol tied to its genuine owner displacements. No finite computational replay is used or needed for those identities.
