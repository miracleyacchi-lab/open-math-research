# A negative-offset all-rank family: (3,3,b,2b+5) by a missing-row reservoir

Mathematical proof proposed for independent audit, no Lean claim. This closes a genuinely negative offset from the old CP0785 perfect c0=2b+6 theorem for two ternary factors. No assertion for arbitrary negative offsets or other first-two-factor sizes.

## Theorem and arithmetic

For all b≥3, format (3,3,b,2b+5) has expected secant dimensions at ALL ranks. Let \(N=9b(2b+5)\), \(S=3b+8\), and \(r_0=6b\). Then \(r_0S-N=3b>0\) and \((r_0-1)S-N=-8\). Thus the true there-and-back adjacent ranks are \(r_-=6b-1,\ r_+=6b\). Fullness at r_+ follows by projecting the last factor of the known full perfect format (3,3,b,2b+6) by one dimension. Specifically choose a surjective linear map on C, project the simple points outside its kernel, and note that every projected tangent column lies in the corresponding true affine tangent; a full old ambient span maps onto the new ambient. We prove the lower rank independent, not just projected from the perfect theorem.

## 1. Point parameters and row/frame conventions

Let D and A each dimension 3, D basis E_0,E_1,E_2; B basis e_i for b rows, label one missing row i0, normal rows \(I=\{i:i\ne i_0\}\). Choose σ a derangement of the normal rows, possible because b−1≥2, and put σ(i0)=i0. Let \(C=U\oplus H,\ U=\langle f_{i,r},1\le r\le2\rangle\) of dim2b, H of dim5; write \(f_*=f_{i_0,2}\).

Use two ordinary points in each (D-cell c,B-row i) except DELETE mark (0,i0,2). Total 6b−1. Write A vectors \(a_{i,r}^c\); in full rows they span hyperplane \(P_i^c\) with nonzero normal \(\pi_i^c\); in the missing row of cell0 use the single line \(P_{i_0}^0=\langle a^0_{i_0,1}\rangle\). C marks are:
\[
 \begin{array}{ll}
 c=0:& w^0_{i,r}=f_{i,r}+h^0_{i,r}\quad\text{for all present marks},\\
 c=1,2,\ (i,r)\ne(i_0,2):&
 w^c_{i,r}=f_{i,r}+\gamma^c_{i,r} f_*+h^c_{i,r},\\
 c=1,2,\ (i,r)=(i_0,2):&
 w^c_*=f_*+h^c_* .
 \end{array}
\]
All H marks are independent parameters in the SAME physical H. The extra f_*-coordinates \(\gamma\) are free scalars. They are essential: normal-row images into cell0 can now use the extra f_* quotient direction as well as H, while other cells identify f_* through their own present mark. Their ordinary W marks at τ=0 are \(q^c_{i,r}=a^c_{i,r}\otimes e_i\).

Let D motions be \(E_c+\tau V^c_{i,r}\) with arbitrary off-cell direction coefficients. Let \(\beta_0,\beta_1,\beta_2\) be distinct scalars. The actual B motions are:
* at normal rows i of non-source cells c=1,2, the common \(B_i^c=e_i+\tau\beta_c e_{\sigma(i)}\) for their two ordinary marks;
* at normal rows i of source cell0, \(B_{i,r}^0=e_i+\tau\beta_0 e_{\sigma(i)}+\tau\delta_{i,r}e_{i_0}\), with \(\delta_{i,1}\ne\delta_{i,2}\);
* at missing-row i0 all B marks stay e_i0.

All points are the actual products of these D,A,B,C marks. No star points, no fused factors and no additional points beyond r_-.

Choose generic A marks satisfying: each present pair independent; for each full normal row the ordinary marks of other rows in its own cell avoid its hyperplane; all other-cell marks avoid a full-row receiver hyperplane; the source normal A pairs have independent projections modulo the missing-row line \(P_{i0}^0\); the non-source missing-row pairs also have independent projections modulo that line. The normal-row second-order coefficients \(\kappa=\pi_j^d(a_{i,s}^c-\theta a_{i,r}^c)\) for non-source donors c and either opposite receiver d, with \(j=\sigma(i)\ne i_0,\ s\ne r,\ \theta=\pi_i^d(a_{i,s}^c)/\pi_i^d(a_{i,r}^c)\), are likewise nonzero. Each condition is a nonzero polynomial or a numerator with required denominator nonzero: independent row planes and a source pair can be specialized to satisfy it, and i≠j. For the missing-row-line projections choose any two independent complementary images. The finite product of these nonzero conditions on the independent A parameters is nonzero, so they hold simultaneously. We also choose non-source D rate differences in BOTH other-cell directions nonzero, i.e. the two marks' V coefficients differ in each such direction; all can plainly hold. The source D rates can be arbitrary generic off-cell choices.

## 2. Exact central core quotient, external ranks and kernel

Let W=A⊗B. In each cell \(P^c=\langle q^c_{i,r}\rangle=\bigoplus_i P_i^c\otimes e_i\), with independent q marks; let \(W_C^c=\langle w^c_{i,r}\rangle\). The C marks are independent (their U projections form, in non-source cells, a triangular perturbation of the full U-basis; in source they are the U-basis with f_* omitted).

In full cells c=1,2, \(T_q+P^c=W\) as in the old proof: own row A-full and all other rows adding the missing slope. Core tangent span is \(P^c\otimes C+W\otimes W_C^c\). The quotient is a copy of H per B-row, since \(\dim W/P^c=b,\ \dim C/W_C^c=5\). In these quotients
\[
 f_*\equiv-h^c_*,\quad
 f_{i,r}\equiv-h^c_{i,r}+\gamma_{i,r}^c h^c_*
 \quad ((i,r)\ne(i_0,2)).
\]
All same-row exterior columns from other cells project as usual using the nonzero \(\pi_i^c\). For normal rows there are four such columns; in missing row there are only three. Choose them independent, so their residual quotient dimensions are one per normal row and two in the missing row of each non-source cell.

For source cell0, \(W/P^0\) has dimension b+1: one direction at each normal row, two at i0. Also \(C/W_C^0\simeq H\oplus K f_*\) of dimension6, with each available \(f_{i,r}\mapsto-h^0_{i,r}\) and f_* remaining free. Core span contains \(P^0\otimes C\). Modulo this, the core contribution at a point is the image of its two-factor A/B tangent against its independent own C mark. At each normal target row j and every point, that image contains the entire one-dimensional row quotient (own full A if same row, otherwise its A slope outside P_j). At row i0, for a normal point (i,r) the A/B tangent image is the one-dimensional line of \(a^0_{i,r}\) modulo \(P_{i0}^0\), whereas for the single point (i0,1) it is the full two-dimensional quotient. This is a ROWWISE direct description: the actual B replacements separately choose each other B row, and actual A replacements choose the own row. Thus the source central core quotient consists of:
- at each normal row j, a six-dimensional \(C/W_C^0\);
- at row i0 a two-dimensional \(A/P_{i0}^0\) tensored with \(C/W_C^0\), of dimension12;
- at row i0 an additional one-dimensional quotient for EACH normal source mark (i,r), namely
\[
 (A/P_{i0}^0)/\langle[a^0_{i,r}]\rangle \ \otimes\ \langle w^0_{i,r}\rangle.\tag{Res}
\]
These latter \(2(b-1)\) dimensions form a reservoir. The own missing-row C mark w^0_{i0,1} has full A quotient and gives no such reservoir.

The exterior columns into source normal rows come from both non-source pairs, four vectors in the six-dimensional C quotient; choose them independent (leaving dimension2). At source row i0 the four exterior columns have C components only in the span of \(w^0_{i0,1}\) and \(C/W_C^0\), so none intersects the reservoir labels \(w^0_{i,r}\) of normal rows. In its 12-dimensional \(A/P_{i0}^0\otimes(C/W_C^0)\) quotient, choose the four projected C vectors of the non-source missing-row marks independent. Their exterior lines are then independent, leaving dimension8. This is possible by generic H/γ choices: the two r=2 marks have quotient f_*+h_*^c, the two r=1 marks can have independent H parts; choose their four vectors independent in dimension6. The choice also makes the subsequent four boundary relation images independent modulo these lines since within each mark-pair the projected A vectors are independent.

All the exterior rank conditions are nonempty polynomial opens. For a normal row choose at that row all γ=0, \(h_*^1=h_*^2=0\), and four independent \(d_r^c=h^c_{j,r}-h^0_{j,r}\in H\) (c=1,2,r=1,2). In each non-source quotient its four exterior vectors are differences spanning the same dimension-four space, and the source exterior four are independent too. For missing-row exterior in non-source cells the three H vectors can be chosen independent, e.g. independent r=1 differences and \(h_*^1-h_*^2\) a third independent direction. These examples establish the individual nonzero minors on the SAME physical parameters, and their finite intersection with the other generic conditions exists.

Consequently no central mixed kernel involves exterior columns. Full cells' core kernels have exactly one relation per point (two per row), the same-row partner A/C swap (intersection \(T_q\cap P\) dimension2 incl own radial). Source normal points likewise each have intersection dimension2, since rank of their A/B tangent modulo P^0 is b, and \(\dim T_q=b+2\). Their central kernel relations are exactly the same-row partner swaps; the missing-row sole point's rank modulo P^0 is b+1, intersection dimension1 so it has no kernel relation. These counts are exact because the C columns of independent q marks are independent, and modulo them the A/B contributions split by the independent C marks. Therefore a central kernel basis consists of:
1. source normal relations: \(2(b-1)\);
2. non-source missing-row relations: 4;
3. non-source normal relations: \(4(b-1)\).
Total \(6b-2\). The central image rank is \((6b-1)S-(6b-2)\).

We prove independence of all these actual relation lifts in the quotient by that central image. Their correction orders differ.

## 3. First-order lifting into the reservoir and the missing-row main block

For any same-row swap r→s in a cell c, use its true tangent-column combination
\[
 R^c_{i,r,s}(\tau)=
 D^c_{i,r}(\tau)\otimes a^c_{i,s}\otimes B^c_{i,r}(\tau)\otimes w^c_{i,r}
 -D^c_{i,s}(\tau)\otimes a^c_{i,s}\otimes B^c_{i,s}(\tau)\otimes w^c_{i,r}.
\]
The first is its A replacement in mark r, the second C replacement in mark s. It vanishes at τ=0. In the non-source common-B cases the B labels are the same. At source normal rows, the extra B rates by mark differ.

**Source normal rows.** The first-order D part into every non-source cell is proportional in its normal B-row quotient to an already present exterior radial from mark r, so zero modulo central image. The common \(\beta_0\) B motions cancel. The own-cell first-order B difference is
\[
 (\delta_{i,r}-\delta_{i,s})E_0\otimes a^0_{i,s}\otimes e_{i_0}
                                  \otimes w^0_{i,r}.
\]
Modulo the source missing-row core, this is nonzero in the reservoir \(({\rm Res})\) for its own mark (i,r), by independence of a_r,a_s modulo the missing-row line and by unequal δ's. These \(2(b-1)\) directions are independent and exhaust the reservoir. They have no component in the main missing-row C/W_C quotient or normal rows.

**Non-source missing-row relations.** Here B marks are fixed e_i0. For c=1 or2, its first derivative into the other non-source cell is killed by the old exterior radial there (one-dimensional W quotient). In source row i0, it has nonzero factor equal to the D-rate difference into cell0, and is
\(E_0\otimes[a^c_{i0,s}]\otimes[w^c_{i0,r}]\)
in the two-by-six main missing-row quotient modulo the four exterior lines. The four C quotient vectors w for c=1,2,r=1,2 are linearly independent by our open condition; each new A direction gives the independent complement to its already present exterior line because the source missing-row quotient is two-dimensional and the pair's A projections are independent. Thus these four first-order images are independent in the main missing-row quotient. They have no reservoir component (their C marks involve only f_i0,r and H, not any normal f_{i,r}). Consequently all first-order directions here and from source normal rows are jointly independent, and their span is supported only in source missing-row summands, not any normal row quotient of any cell.

## 4. Non-source normal relations: explicit second-order correction and four-by-four transfer

For a non-source donor c and normal row i, its ordinary r,s have a common B-frame \(B_i^c=e_i+\tau\beta_c e_j\) with j=σ(i) normal and different from i. At τ0 their D first derivative into both other cells is killed by exterior radials in the normal row (each receiver has one-dimensional W quotient there, including source), so it admits the actual correction from the earlier perfect theorem. For each receiver d, in row i decompose
\(a_{i,s}^c=\theta a_{i,r}^c+\sum_{u=1}^2\eta_u a_{i,u}^d\)
using its full row hyperplane and the required nonzero normal of \(a_{i,r}^c\). With Δ_d the corresponding D rate difference, subtract τΔ_d times the actual D-replacement at mark r into E_d multiplied by θ, plus the two actual C-replacements at receiver marks (i,u) with direction \(w^c_{i,r}\) multiplied by η_u. This analytic corrected relation cancels its degree-one coefficient exactly, just as in the old proof. The corrections are true global tangent columns, not artificial standalone row contributions.

At degree two the component on the NORMAL target row j of receiver d projects to
\[
 M_{c,r}^{d}=
 \Delta_d(\beta_c-\beta_d)\kappa^{c,d}_{i,r,s}\, [w^c_{i,r}]
 \tag{T}
\]
in its row C quotient further modulo exterior. Indeed the common B shifts are as before; in source receiver0 the extra mark-dependent B components of the C correction go into missing row i0 only, irrelevant for this projection. The D motion corrections at the original normal row i are killed by its exterior radial in any receiver, or by own C-span in the source, exactly as before. No other normal row receives a projected coefficient. Any additional missing-row term in the corrected relation is allowed: we will prove injection after projection to the normal-row quotients, a disjoint space from all first-order images. Every scalar factor leading (T) is required nonzero by the fixed generic A and D conditions and distinct β.

For each normal input row i and normal target row j=σ(i), there are exactly four such relation columns: two marks from each non-source donor c=1,2. The receiver quotients at row j have dimensions 2 for source0 and 1 each for non-source1,2. We show their four-by-four map has rank4 by a local nonzero determinant witness on the actual physical H/γ variables for rows i,j.

For this single determinant specialize \(h_*^1=h_*^2=0\) (we are only witnessing a polynomial nonzero; boundary conditions can be imposed by a separate open). At row j set γ=0 and choose
\(h^1_{j,r}-h^0_{j,r},\ h^2_{j,r}-h^0_{j,r}\) (r=1,2) to be four independent vectors spanning a subspace H_0 of the common five-dimensional H. The non-source exterior lists at row j span that same H_0, since they consist of differences from source0 and between cells1,2. The source exterior spans H_0 inside H⊕K f_*, leaving two directions \(H/H_0\) and f_*. Write ℓ for a nonzero linear form on H killing H_0.

At the distinct input row i, choose
\[
 \ell(h^1_{i,1})\ne\ell(h^2_{i,1}),\quad
 \ell(h^1_{i,2})=\ell(h^2_{i,2})\ne\ell(h^0_{i,2}),\quad
 \gamma^1_{i,2}\ne\gamma^2_{i,2}.
\]
These assignments freely use the SAME H and γ coordinates on input row i, disjoint from target row j variables. In either non-source receiver e, w from the other donor c projects to \(h^c_{i,r}-h^e_{i,r}\) in H because h_*^e=0 at this witness, so its residual scalar is nonzero for r=1 and zero for r=2. Thus the two r=1 columns from the two donors give independent pivots in the two one-dimensional non-source receiver quotients. The r=2 columns from the two donors have no entries there. In the source receiver0 their projections are
\[
 (\ell(h^c_{i,2}-h^0_{i,2}),\ \gamma^c_{i,2}),\qquad c=1,2,
\]
in \(H/H_0\) and f_*. The first coordinates are equal nonzero and the second unequal, making them independent. Multiplying each entry by its appropriate nonzero coefficient from (T) preserves this pivot argument: each r=2 vector has just its source receiving factor, so the whole vector is scaled nonzero. Therefore all four columns are independent for this determinant.

This witness is deliberately local to a single normal target row quotient. The underlying determinant is a nonzero rational function of the common independent physical H/γ choices (use basis charts on the exterior lists). Its denominators are covered by the nonempty exterior rank opens; equivalently use a maximal quotient minor after adjoining the exterior columns to avoid rational coordinates. The displayed assignments show it is not identically zero on the same global parameter space; they need not satisfy the boundary rank witness with h_* specialized to zero. All the nonzero rank opens for normal rows, boundary missing-row four C vectors, source reservoir and external independence meet generically since they are finite intersections in the irreducible parameter space. There is no assumption of separately duplicated H vectors for different rows/cells.

Because σ on normal rows is bijective, the normal target row quotient blocks of these second-order images are disjoint as i varies. Each has the proved full four-column rank, so all \(4(b-1)\) normal non-source relations lift independently modulo the earlier first-order images. Any additional missing-row components of their degree-two coefficients cannot hurt this injectivity, since their normal-row projections alone are independent and all earlier first-order images project to zero on those normal quotients.

## 5. Mixed-order exact lifting to independent affine tangents

Choose actual tangent columns with limits a basis of the central image. Add the source normal and non-source missing-row relation combinations divided by τ (they have zero constant and independent first-order images in the central quotient), and add the non-source normal corrected combinations divided by τ² (they have zero constant and first-order coefficients by the explicit full tangent corrections). For the latter the normal-row quotient images are independent and disjoint from the span of the earlier first-order images. Therefore these coefficient limits together are independent. Their number equals central rank plus the full central kernel count \(6b-2\), namely \((6b-1)S\); this is the exact number of independent affine tangent columns desired at rank r_-. A corresponding minor is nonzero for generic nonzero τ. All divided combinations are actual tangent-column combinations over K(τ) obtained from actual physical one-factor replacements at the fixed r_- points. This gives r_- independent, and with the projected upper at r_+ all ranks are as expected.

This proof is deliberately ternary-specific: the missing-row reservoir count and four-by-four block argument use exactly two non-source cells and two marks per full row. Extending negative offsets and general a,d requires its own reservoir transfer analysis; no such generalization is claimed.
