# Both-negative integer offsets with strictly positive leading floor room: unconditional eventual independence

30 December 2026 JST. This removes the finite-seed hypothesis of AOP-2-BothNegativeIntegerOffsets-ActualMultigridCornerExtension-FiniteSeedReduction.md whenever the leading expected floor room is strictly positive. The boundary of zero leading room is NOT solved here. Uses the same actual pure multigrid corner and its two-scale perturbation, plus a new generic radial separation lemma and a third physical perturbation. No numerical scans or H3 Lean work.

## 1. Statement

Let a=t+A, t,A>=2, s,s'>0 fixed integers, and put P=a-2. Consider compatible integer widths (b,c) on
    r=tb-s=Ac-s'>0.
Assume
    M=t s+A s'-At P>0.                                         (1)
Then for every sufficiently large compatible pair (b,c), the actual r pure-point affine tangent sum has dimension r(a+b+c-2). This is an unconditional eventual independence theorem, not a finite-width universal claim. For actual critical-floor sequences among these pairs, this proves the floor. The separate true upper proof, where available, is still needed for an all-rank classification.

The constructive threshold is as follows. Take the multigrid size D as specified in §1 of the cited source. Put p=AD,q=tD,R=AtD. Along each of at most gcd(t,A)D residue classes of the compatible affine integer line, take its first positive base pair (b0,c0) satisfying
    b0>=max(a,s(t q+1)),  c0>=max(a,s'(A p+1)),
    r0=tb0-s=Ac0-s'>0.
One may also impose an intended sorted condition preserved by further increments, and the underabundant sign if desired. Denote E0=r0(a+b0+c0-2). Then every pair in that residue class reached by at least E0 increments (p,q) is independent. This very conservative explicit bound uses no unknown rank seed. One may replace E0 by any known upper bound for the actual generic independence defect at the base. Each positive defect will decrease by at least one per increment, after which the earlier recurrence preserves independence.

The proof uses exact complex algebraic rank arguments in actual pure coordinates. In particular it does not presume the old tuple independent.

## 2. Generic radial span separation by actual projected cokernels

Let W=C^a, E=C^N, 2<=k<=a-2, A'=a-k, and 1<=d<=N with R=kN-d positive. For generic R pure radial points in W⊗E with span S, the following are true.

(i) The radial points are independent and there exist finitely many codimension-k subspaces H such that each projected radial tuple in (W/H)⊗E is independent.

(ii) The conormal S^perp is spanned by the union of its subspaces
    S^perp∩(H^perp⊗E^*)
over generic H with that projected independence. Equivalently, for every u outside S, for a nonempty open of H the image of u is nonzero in the actual projected radial cokernel
    F_H=((W/H)⊗E)/image(S).
The generic S conclusion means one nonempty rank open in actual pure-point parameter space with this property for every u outside its span, not an independently chosen abstract S.

Proof by a pure-chain witness. For d=1 put k-1 generic independent W labels at every E coordinate e_j, with W-span T_j. At every adjacent pair add one actual mark z_j⊗(e_j+e_(j+1)), z_j generic in W. These kN-1 labels are independent in W⊗E: local constraints on the dual are independent, and the links are its N-1 independent scalar conditions, as follows also from any generic k-dimensional projection. The exact conormal consists of columns ell_j∈T_j^perp satisfying the adjacent linear equations
    ell_j(z_j)+ell_(j+1)(z_j)=0.
Each T_j^perp has dimension A'+1; each link may be imposed independently (choose nonzero coefficients locally and solve successively in the next column). Its conormal dimension is A'N+1.

For a generic k-plane K=H^perp in W^*, each K∩T_j^perp is a line with nonzero adjacent link evaluations. Thus the projected radial conormal is exactly the one-dimensional space of columns u_j ell_j, ell_j a generator at j, with recurrence
    u_(j+1)=-u_j ell_j(z_j)/ell_(j+1)(z_j).
All scalar factors are nonzero. We show that as K varies these one-dimensional conormals span the whole conormal of the pure chain.

For any position h>=2, choose a generic nonzero covector ell in
    T_h^perp∩z_(h-1)^perp
of dimension A'. Choose the local spans and links generically so this intersection is not contained in any T_j^perp for j≠h, and, if h<N, is not contained in z_h^perp. Such conditions are finite nonempty rank opens: the local subspaces and links are independently variable, and for generic distinct T_j the displayed A'-space can be chosen not contained in T_j^perp; an independent z_h is not annihilated by the entire space. Also T_j^perp is not annihilated by any adjacent link. Thus a generic ell avoids all those subspaces. For h=1 use a generic ell in all of T_1^perp, dimension A'+1, and the same avoidance of other local spaces and outgoing link.

Choose K a generic k-plane containing this ell. It meets T_h^perp exactly in the prescribed line and other T_j^perp in lines. Indeed extend ell by k-1 free independent vectors; the minimal possible intersection with T_h^perp is one. For j≠h the given ell lies outside T_j^perp, and any prescribed generic line in T_j^perp can be realized as its intersection by extending the span of ell and that line with k-2 generic further vectors (k>=2). Hence for every j≠h its intersection line can avoid both adjacent link zero hyperplanes, each a nonempty open on the Grassmannian of k-planes containing ell. For h the outgoing link is nonzero by choice and the incoming link is zero exactly when h>=2. The various finite open conditions on this irreducible Grassmannian meet. All local intersection ranks stay one in a neighborhood of the chosen K.

When h>=2, approach this K by actual generic k-planes at which all adjacent evaluations are nonzero. This is possible since each forbidden zero is a proper algebraic condition in the full irreducible Grassmannian. Choose local line generators continuously in a pivot chart. In the forward recurrence, the denominator at step h-1 tends to zero while its numerator and all other link coefficients tend to nonzero constants. Normalize the conormal by u_h. Its earlier columns tend to zero and the h-th column to ell up to nonzero normalization; later columns have finite limits from the recurrence. This limiting conormal lies in the linear span of the generic projected conormals, which is a finite-dimensional linear subspace and hence closed. For h=1 directly choose such a generic K with leading line ell, no pole needed. Thus for every h we obtain suffix-supported conormals whose first nonzero column ranges over a spanning set of the indicated dimension (A'+1 if h=1, A' otherwise). Choose a basis of leading directions of each type from the generic open in that linear space. The resulting conormals, ordered by h, are linearly independent by their leading coordinates. Count (A'+1)+(N-1)A'=A'N+1, exactly the full conormal dimension. This proves the span assertion for one chain. The argument includes N=1, for which there are no links.

For d>1, partition N coordinates into d nonempty chains, each with generic local spans and links as above. The actual radial labels count kN-d. Their total conormal is the direct sum of the pure-chain conormals. For generic K each chain contributes its own separately supported one-dimensional projected conormal, so the preceding spanning argument applies to every chain individually. When taking a limiting K for one chain, choose the approximating generic K also good for all other chains (finite opens); the separately supported conormal from the chosen chain exists throughout and has zero components on the others. Consequently the full S^perp of dimension A'N+d is spanned.

The span in this witness is finite-dimensional, so finitely many actual good K choices already supply a basis; if the span used a limiting vector, the same span by definition is generated by a finite subset of nonlimiting vectors as well. For this fixed finite H tuple, maximal radial independence and the conormal-spanning rank are nonempty Zariski-open conditions in actual radial pure coordinates (on ordinary rational kernel charts). Therefore generic actual S has the property, with these fixed H choices. For every u outside such an S at least one of the chosen projections detects it by duality. At fixed S and u, the actual projected rank condition and detection are nonempty opens in H (restriction to its generic-rank chart). This proves (ii) for generic H and any given u outside S. No assertion that every H detects every u simultaneously.

## 3. Every nonzero old tangent dependency leaks in EACH cross orientation

Use generic old r pure points x_i⊗b_i⊗c_i of format (a,b,c) satisfying the width gates in §1. Their two actual radial spans are
    S_AB=span{x_i⊗b_i}, S_AC=span{x_i⊗c_i}.
Their dimensions are r=tb-s=Ac-s', and §2 applies to each, since b>=s,c>=s'. Both are independent and satisfy the conormal-separation assertion: these are nonempty generic conditions in the common old W,B,C tuple space, obtained for AB and AC separately and intersected.

In addition the span S_AB intersects the genuine two-factor tangent of each own radial mark only in its own radial line. To prove this generic property, quotient by that fixed mark's two-factor tangent, giving (W/<x_i>)⊗(B/<b_i>). The other r-1 pure labels have independent generic images because
    r-1 <= (a-1)(b-1).
This follows from r=tb-s, a-t=A>=2, b>=a, s>=1. For a fixed i, after fixing nonzero x_i,b_i the other labels project as generic independent pure coordinates; independent pure witnesses exist up to the ambient dimension (take coordinate tensor basis). Thus the rank assertion is a nonempty open. For all i simultaneously intersect these finitely many opens. The same proof for S_AC uses a-A=t>=2,c>=a. Together with radial independence this gives exactly the claimed intersection in both cases.

Let z be any nonzero actual old tangent dependency, in a per-mark tangent parameterization with full A/W-arm and B,C velocity complements to the radial directions:
    sum_i [alpha_i⊗b_i⊗c_i + x_i⊗beta_i⊗c_i + x_i⊗b_i⊗gamma_i]=0.
Set u_i=alpha_i⊗b_i+x_i⊗beta_i in the own AB tangent, and v_i=alpha_i⊗c_i+x_i⊗gamma_i in the own AC tangent. There is at least one i with u_i outside S_AB. Otherwise every u_i is radial by the preceding own-tangent intersection, forcing beta_i=0 and alpha_i=lambda_i x_i under the chosen velocity gauge. Then the full relation becomes sum_i (x_i⊗b_i)⊗(lambda_i c_i+gamma_i)=0. The independent actual radial labels imply lambda_i c_i+gamma_i=0 for every i, so lambda_i=0,gamma_i=0 by the chosen complement, and z=0, contradiction. By exact transposition there is at least one j with v_j outside S_AC also. Thus a dependency can be detected separately in either orientation; this is stronger than merely at least one of the two.

By §2, the detected u_i projects nonzero into the actual F_H for generic A-dimensional H⊂W, and v_j likewise into actual G_V for generic t-dimensional V⊂W. These statements refer to this true relation of the fixed old tuple, not to a formal arbitrary derivative vector.

## 4. Old and new common generic choices

At fixed b,c,r take a generic old tuple maximizing its actual tangent rank, and let its independence defect be e_old>=0. Choose it to meet the two separation and local intersection opens of §§2–3. Also ensure that at one fixed generic new multigrid W-label tuple from §3 of the earlier source the two joint cross coefficient maps of its §2 hold. This is possible: at that fixed new W-label tuple the two free-coefficient hypotheses have nonempty opens in the same old pure parameter space by the chain proof, so intersect with all the just-listed opens and the true maximum tangent-rank open. In particular, for this chosen old tuple the permissible new W-label tuples for the two free-coefficient maps include a nonempty rank open (containing the fixed witness).

If e_old=0, use the earlier corner recurrence and continue. If e_old>0 fix a nonzero true old relation z and the indices from §3. We will choose a new target column or row with unused cross-coker room. The exact intended target index is decided by the arithmetic schedule below, before choosing the generic multigrid W labels. Its span H_l (or V_k) varies dominantly over the corresponding Grassmannian as its unrestricted A (or t) actual W-labels vary in the corner. Hence by §3 there is a nonempty open in new W-label space detecting u_i (or v_j) at that target. Intersect it with the nonempty joint coefficient open for this already fixed old tuple, and all the earlier corner common generic conditions. Thus one genuine old/new W tuple realizes the needed detection and all free cross maps; we did not choose new spans independently of actual marks.

## 5. One unused physical cross coordinate when M>0

The multigrid construction of the earlier theorem uses p=AD,q=tD,R=AtD. Its true cross cokers have total dimension
    q s+p s'=D(ts+As').
The corner relation kernel has dimension R P. Our construction kills these using exactly R P independent projected cross vectors, all in these two cross summands. Thus the difference is D M>0. More concretely:
* If no side is deficient in §1 of that theorem, the ordinary matrices use C0=A(t-1) rows per new column and B0=t(A-1) rows per new row; at least one has strict spare room.
* If s'<B0 and s>C0, the schedule sends all excess B-relations to unused actual F_l rows. It uses precisely eD extra rows therein, with e=A(B0-s'). Since total spare DM is positive, some target column has strictly fewer selected ordinary+mixed columns than its dimension s. The opposite case is literally transposed.

Choose one such target index. If it is a column l, use the true dependency's detected u_i from §3; if a row k, use v_j. At that target choose ALL prescribed ordinary and mixed corner relation image vectors so their independent span does not contain the nonzero detection vector in that coker. This is possible because their number is strictly smaller than the coker dimension, and the actual coefficient-map construction in §§5–8 of the previous source permits arbitrary independent assigned vectors (ordinary pivot images and the additional one-origin-per-target mixed vectors). The other targets keep their prescribed independent vectors. This does not change any source relation counts or cyclic assignment. It uses the actual free simultaneous maps proven by pure chains.

At fixed old and new W labels, run precisely the internal eta and external epsilon perturbations of the previous construction. Old marks are still unchanged. Although the old core may be defective, take a basis of its true span as the old core pivot set; the new core and cross pivot sets remain the independently proved bases. The only additional baseline relations besides corner relations are the true e_old old-core relations, supported only on old-core columns. They do not mix into the new core/cross elimination. The earlier two Schur-complement proof therefore injects the entire corner relation kernel exactly as before, while all the old-core relations remain exactly zero relations. In the enlarged tangent parameter space the actual rank is consequently exactly its full count minus e_old (lower by the injected corner proof, upper by those old relations).

We also retain the selected detection vector as a genuinely unused quotient direction for sufficiently small finite eta,epsilon. Here is the precise limit argument. Fix eta suitably small first. At epsilon=0 the whole baseline span is the direct sum of old/core and the two genuine cross summands. For the first external derivative each corner relation is mapped into the cross summands only (one new-axis change in a tensor factor), so the limit span as epsilon tends to zero is the baseline plus these first derivative images. This follows by selecting independent baseline columns, replacing the relation columns by their actual corrected differences divided by epsilon, and projecting by the baseline pivots. Their independent quotient minor is nonzero for the chosen eta. The old e_old relation columns remain zero and do not alter the span.

As eta tends to zero, for the residual relation columns of the first external map use its ordinary pivot eliminations and divide by eta. By the previous theorem this limit basis is the actual baseline plus the ordinary prescribed cross images and the additional sparse prescribed mixed images, with below-cross pivot collateral eliminated. These lie in the exact selected subspaces of the baseline cross cokers and have the claimed independent count. All rank-open statements are finite nonzero-minor statements, not approximate numerical tests. At the selected index the fixed tensor u_i⊗f_l (or e_k⊗v_j in the transposed ordering) has projected class outside this limit span by our choice of that unused detection direction. It remains outside for sufficiently small nonzero eta, then sufficiently small nonzero epsilon, by the same nonzero completed-column minor. Choose those two finite values. This is the same perturbation order as the earlier construction and introduces no requirement that the two-scale quotient chart be independently arbitrary.

## 6. A third genuine perturbation reduces at least one old defect

At the finite tuple just chosen, the old dependency z remains an exact dependency of the actual enlarged tangent columns, since its coefficients use only the original old A-arm and old B,C velocity directions. Suppose the selected unused direction is column l (the row case is transposed). Change just the C factor of its detected old mark i from c_i to c_i+tau f_l, f_l the new column basis vector, keeping all other factors fixed. Prolong the old arm velocities as their fixed old vectors; together with the other tangent columns these still span the true tangent image for small tau, because the original chosen tangent velocity complements remain complements on a nonempty neighborhood. The derivative of the fixed old relation coefficient combination at tau=0 is exactly
    (alpha_i⊗b_i+x_i⊗beta_i)⊗f_l = u_i⊗f_l.
The own C-arm term is independent of that mark's C factor and has derivative zero; all other marks are unchanged. This is the genuine physical derivative and it is outside the actual full enlarged span at tau=0 by §5. Choosing a basis of that span and adjoining the relation column divided by tau proves rank increases by at least one for sufficiently small finite tau. Thus the generic independence defect in the enlarged format obeys
    e_new <= e_old-1   if e_old>0.
If e_old=0 the earlier recurrence gives e_new=0. No assumption that old or new conormal forms are independently generic enters this rank increment.

## 7. Eventual independence on each compatible line

Every increment (p,q) leaves s,s' unchanged and preserves all width gates, so the preceding generic argument can be reapplied at each new width, choosing a generic tuple in that width with its true maximal rank rather than requiring the exact literal prior tuple to satisfy every new open. The defect e is a nonnegative integer; at each step with e>0 it drops by at least one, and at zero it stays zero. Hence at most the initial e_old steps are needed, and the crude unconditional bound e_old<=r0(a+b0+c0-2)=E0 proves the threshold of §1. The residue classes and sizes are explicitly determined by the same integer affine line. No base rank needs to be computed.

The strict leading inequality is essential in this proof: when M=0 the entire new cross-coker room is used by the multigrid corner, and §5 cannot provide the unused detection direction. The earlier conditional finite-seed recurrence still holds there, but seed removal for those zero-leading lines requires another argument. No such boundary closure, no finite-width universal claim, and no full AOP conclusion is made here.
