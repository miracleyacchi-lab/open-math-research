# Zero-leading both-negative integer offsets: protected-column multigrid defect descent

30 December 2026 JST. This proves unconditional eventual independence on the exact zero-leading-room lines under the protected-column gate stated below. It includes the balanced integer offsets and a substantial unequal-offset range. The proof does not assume an unused cross row (there is none). It uses the exact conditional multigrid extension and generic radial detection from the strict-leading theorem, with a new old-core bilinear cancellation. No seed checks or H3 Lean work.

## 1. Exact scope and threshold

Let a=t+A>=6, t,A>=2, P=a-2, and s,s'>0 fixed integers satisfying
    t s+A s'=At P.                                             (1)
Consider all integer compatible widths r=tb-s=Ac-s'>0. Write
    C0=A(t-1), B0=t(A-1).
The theorem applies in the following cases:
- s=C0 and s'=B0 (balanced offset split);
- s'<B0, hence s>C0, AND s'>=A-1;
- s<C0, hence s'>B0, AND s>=t-1 (the transposition of the preceding).
Then all sufficiently large compatible widths have actual independent tangent sum at r pure points. For actual floor r this is the true floor; no upper proof is asserted here.

Orient the factors so s'>=A-1 and s>=C0; in the balanced case either orientation is available. This is exactly the no-deficient or B-deficient orientation. Put e=A max(0,B0-s'), u=s-C0. In the deficient case e=t u by (1). Choose D>=1+ceil(e/t) in the deficient case and D>=1 otherwise, as in the prior multigrid theorem. If A=2, impose additionally D(t-2)>=a; here t>=4 since a>=6. (In the transposed case these definitions apply after swapping t,A and B,C.) Put p=AD,q=tD,R=AtD.

Choose any starting compatible pair in each of at most gcd(t,A)D residue classes of the affine integer line satisfying
    b>=max(a,s(3t q+1)),   c>=max(a,s'(3A p+1)),   r>0.         (2)
The width ×3 is for three alternative multigrid W-label sets used only to find one actual perturbation. If its old tangent defect is e_old, the next format with widths b+p,c+q and rank r+R has generic defect at most max(0,e_old-1). Thus every compatible pair after at most the initial full parameter count r0(a+b0+c0-2) increments is independent, without any finite-seed hypothesis. This is a conservative explicit eventual bound, not a claim about all finite widths.

The remaining zero-leading cases with a deficient side offset s'<A-1 (in this orientation) or s<t-1 after transpose are not proved here. The previous finite-seed conditional recurrence still applies there. No full AOP claim.

Dependencies: exact characteristic-zero actual proofs AOP-2-BothNegativeIntegerOffsets-ActualMultigridCornerExtension-FiniteSeedReduction.md, in particular its joint pure-chain coefficient lemma, its physical corner and mixed transfer formula (5); and AOP-2-BothNegativeIntegerOffsets-StrictLeadingRoom-DefectDescent-SeedlessEventualFloor.md §§2–3 for radial separation, true relation detection and the physical rank increment. These are mathematical source proofs, not a Lean import.

## 2. Positive old conormal and detection of a nonzero dependency

The exact expected deficit along this line is constant
    abc-r(a+b+c-2)=a s s'/(At)>0,
by substituting (1) and c=(tb+s'-s)/A. Thus the actual old conormal is nonzero in every format, whether or not the old tangent is defective.

Choose a generic old tuple maximizing actual tangent rank. Its two independent radial spans S_AB=span{x_i⊗b_i}, S_AC=span{x_i⊗c_i} satisfy the generic radial separation and each own two-factor tangent intersection is just the radial line, by §§2–3 of the strict-leading source. Those opens apply because the width gates (2) imply the required sizes and t,A>=2. If its defect is zero, simply apply the previous conditional multigrid recurrence. If positive, fix one nonzero old dependency z and a nonzero old conormal tensor T.

As proved there, with the genuine parameterization
    sum_i [alpha_i⊗b_i⊗c_i+x_i⊗beta_i⊗c_i+x_i⊗b_i⊗gamma_i]=0,
some u_i=alpha_i⊗b_i+x_i⊗beta_i lies outside S_AB. Fix such a u=u_i from a fixed old label i. Hence for generic A-dimensional H⊂W its class [u] in ((W/H)⊗B)/image(S_AB) is nonzero. Likewise a transposed orientation is legitimate if that orientation is used; the proof below uses this B-side u. Notice we do NOT claim T(u⊗w) nonzero for some w. In fact true rank stationarity could force that expression zero. We will separate the individual pieces of a genuine cross cancellation instead.

## 3. Three alternative actual corner choices and a joint-kernel nonvanishing

Take three alternative sets of generic W-labels for the same D-grid corner. In each corner k=1,2,3 there are A rows and t columns per block, one actual label x_ij per occupied cell of each diagonal block. Offblock cells have the true complementary row and column spans V_i=span_row(x_ij) (dimension t) and H_l=span_col(x_ij) (dimension A) as in the earlier source. Require all H_l over the three alternative sets pairwise distinct, and similarly all V_i. These are finite nonempty generic rank conditions. They hold jointly with all the earlier corner generic rank conditions.

For a fixed old tuple and a fixed alternative corner, define its actual coefficient maps as in the earlier source:
    Phi_B^k:B -> direct_sum_(columns l in k) Hom(W/H_l,F_l),
    Phi_C^k:C -> direct_sum_(rows i in k) Hom(W/V_i,G_i),
where F_l and G_i are the projected old radial cokers of dimensions s,s'. Put K_B^k=ker Phi_B^k, K_C^k=ker Phi_C^k. By (2) the pure-chain lemma applies simultaneously to the union of all 3q distinct H_l and separately to all 3p distinct V_i: choose the old tuple so the combined three maps are surjective on both sides.

This is compatible with the old tuple and the detection conditions. First fix one generic triple of alternative W tuples, choose the old pure tuple in the nonempty common open of their two union coefficient-map conditions and the old generic rank/radial separation/own tangent conditions of §2. Each old-side open is nonempty in the common full old W,B,C parameters; all intersect. Fix that old tuple, its actual nonzero relation and its conormal T. The combined map conditions now give a nonempty open in the triple of new W tuples (containing the fixed witnessing triple). For each chosen protected column specified below, the column span H_l varies dominantly over the A-plane Grassmannian as its actual W labels vary, so require the actual [u]≠0 in every one of those protected columns across all three alternatives. These are finitely many additional nonempty opens in the same new W-label parameter product. Impose them together with the simultaneous corner generic conditions. This ensures one common old tuple, not separately specialized old radial spans.

The dual row subspaces L_B^k=(K_B^k)^perp⊂B^* form a direct sum over k=1,2,3: this is precisely the dual injectivity of the actual combined onto Phi_B. Likewise the three L_C^k in C^* form a direct sum. Consequently every nonzero T∈W^*⊗B^*⊗C^* is nonzero on W⊗K_B^k⊗K_C^k for at least one k. To prove this elementary assertion, decompose B^* and C^* by these three direct summands and arbitrary complementary summands. Vanishing on the k-th kernel product means membership in
    W^*⊗(L_B^k⊗C^* + B^*⊗L_C^k),
because restriction to the two kernels is the tensor quotient by these two summands. If it happened for all three k, every block of the resulting direct sum would have to be supported in row group k or column group k for all k=1,2,3. Two block indices cannot cover all three distinct k, so every block vanishes and T=0. Contradiction.

Select a single corner k with this nonvanishing, and actual vectors beta∈K_B^k, omega∈K_C^k so that the linear functional X↦T(X⊗beta⊗omega) on W is nonzero. All three alternatives are used only for this existence argument; only ONE is used for the actual next tuple. Omit its superscript.

## 4. Protected columns and the required source label

In every one of the selected corner's D blocks designate one protected column l. Its C factors will remain exactly f_l under the internal perturbation eta. For the B-deficient case this is arranged by putting ALL A-1 B-relations originating at the protected column among the s' ordinary independent B pivot relations at each target row k. This is possible precisely because s'>=A-1. Choose the remaining s'-(A-1) ordinary pivot relations from other columns. Thus every residue B-relation belonging to the first exterior cross-map kernel comes from a non-protected column. Run the earlier cyclic allocation of these e residue B-relations per block to distinct offblock columns, with u extra per target column. Equality e=t u allows exactly u assigned pairs per column position. Use the same actual sparse internal C tilt of §§6–8 in that source; its gamma coefficients come only from source cells of each residue relation, so none of the protected-column marks has any internal C tilt. Incoming gamma from other blocks toward a protected column does not change the C factors of the protected column's own marks. In the balanced case there are no residue relations or internal tilt. All ordinary C-relations are injective per column since s>=C0, including at protected columns.

For a fixed protected column l, every X⊗beta projects to zero in F_l since beta∈ker Phi_B. The actual projected radial independence gives a unique splitting
    X⊗beta = S(X)+sum_v P_v(X),
    S(X)∈S_AB,   P_v(X)∈x_vl⊗B,                             (3)
where v runs over the rows of that block. The splitting is exact since ker of the quotient to F_l is S_AB⊕(H_l⊗B), and the x_vl form a basis of H_l. Each P_v depends linearly on X (at fixed beta). Define f_v(X)=T(P_v(X)⊗omega). Since T annihilates S_AB⊗C, their sum is T(X⊗beta⊗omega), the fixed nonzero functional. Also f_v(x_v'l)=0 for v'≠v: in (3) a vector x_v'l⊗beta already belongs to its unique H_l basis summand.

We claim some protected column l has a row v and a source label X=x_ij with i≠v,j≠l in its block and f_v(X)≠0. If not, for each protected column the functional f_v vanishes on every x_ij from rows i≠v (all j≠l by assumption, and j=l by the last sentence above). Thus it vanishes on sum_(i≠v) V_i. If (A-1)t>=a, the generic actual row-label tuples from these rows span W, hence f_v=0 for every v and the sum is zero, contradiction. This inequality holds for A,t>=3, and for t=2,A>=4. The only other case for a>=6 is A=2,t>=4. Then f_1,f_2 vanish on V_2,V_1 respectively, so their sum, the SAME functional X↦T(X⊗beta⊗omega), vanishes on V_1∩V_2 of that block. Across the D distinct blocks these kernel intersections of dimension t-2 generically span W when D(t-2)>=a. This is another nonempty generic corner open: each pair of generic t-planes in (t+2)-space has a generically variable intersection of dimension t-2, as can be seen by choosing it first and two complementary quotient 2-planes; the actual row tuples can be any bases of those t-planes. Blocks have independent W-labels, hence one can realize any generic intersections, then intersect this rank open with all other corner conditions in §3. Thus the same functional would vanish on W, contradiction. The claim holds.

Select such a protected column l, row v and source cell (i,j) with i≠v,j≠l. Its ordinary C-relation into the protected target cell (i,l) is designated. The detecting old u fixed in §2 has nonzero class in F_l by §3.

## 5. Prescribe its exact cross image and preserve all cross ranks

Use the actual free coefficient maps and corner external shifts d_ij∈B, w_ij∈C. In F_l prescribe the ordinary C-relation of the selected source X=x_ij into (i,l) to have exactly image [u], that is
    [X⊗(d_ij-d_il)]=[u].
This vector is nonzero. Complete it to the ordinary prescribed independent vectors in that target coker and then the assigned additional mixed vectors if any. Count is exactly dimension s because of (1) and the balanced cyclic allocation. At all other columns do the same independent assignment. Ordinary B pivots and mixed repairs are constructed exactly as in earlier source, respecting protected columns; choosing arbitrary values of the designated nonzero C-relation is permitted by the actual per-cell coefficient maps and does not affect the sparse extra repairs from OTHER origin blocks. There is no hidden conflict with a protected target column receiving a sparse offblock repair: that repair uses d maps of source cells in a different block, while the ordinary columns are from its own block.

Now vary two actual external vectors:
    d_ij -> d_ij+xi beta,    w_vl -> w_vl+zeta omega,          (4)
with beta,omega as in §3. These preserve every component of every joint map Phi_B,Phi_C, so the entire ordinary first exterior relation map (formula (4) of the earlier source) is unchanged. Its exact mixed repair formula (5) is unchanged as well: every appearance of an external d vector there is evaluated on a W label modulo an actual F_target, and beta is in the kernel of all these maps; w does not occur in that mixed F formula. Below-cross collateral is irrelevant in that rank proof since the ordinary B pivots already saturate all G. Consequently for every finite choice of xi,zeta the same leading two-scale full column rank proof for all corner relations holds. This is an actual rank statement with fixed old and W marks, not arbitrary left/right row data.

## 6. Exact old-core cancellation and a nonzero bilinear coefficient

Write D0=d_ij-d_il (this notation is a vector, not the number of grid blocks). The chosen cross equality means
    u-X⊗D0 = S0+sum_h x_hl⊗z_h,
    S0∈S_AB, z_h∈B.                                         (5)
This decomposition is unique for the actual radial/column span as before. Set Lambda in the OLD CORE tensor W⊗B⊗C to be
    X⊗D0⊗w_il + sum_h x_hl⊗z_h⊗w_hl.                        (6)
With all variables other than xi,zeta fixed as in (4), T(Lambda) is a polynomial of degree at most one separately in xi,zeta: D0 and all z_h vary linearly in xi, and the w's linearly in zeta. Its xi*zeta coefficient is exactly -T(P_v(X)⊗omega)=-f_v(X)≠0. Indeed in (5) the xi derivative equals minus the splitting (3) of X⊗beta, and since v≠i the first term of (6) does not involve w_vl. No other term has a mixed coefficient. Choose finite xi,zeta making T(Lambda)≠0. Since T is an old actual conormal, Lambda is outside the old tangent span.

We verify the physical meaning of (6) at all finite perturbations, avoiding the potential issue of mixed eta-normalized relation collateral. The protected-column marks have full C factor f_l+epsilon w_hl EXACTLY, no internal tilt. The B factor in every new cell is e_i+epsilon d_ij (internal B unchanged). The C relation into (i,l), using C-arm velocity f_l+epsilon w_il, minus the corresponding A-arm, is therefore the exact tensor
    epsilon X⊗D0⊗(f_l+epsilon w_il).
This is true even when that source's own C factor has an internal tilt, because the actual C-arm is independent of its own C factor. Hence for nonzero epsilon its normalized value is in the actual tangent span. Each x_hl⊗z_h⊗(f_l+epsilon w_hl) is an actual new B-arm with old B velocity z_h. Each S0⊗f_l is the corresponding true sum of OLD C-arms, old points unchanged. Add these actual tangent vectors using (5). Their sum is exactly
    u⊗f_l + epsilon Lambda.                                  (7)
This identity holds for any finite eta and nonzero epsilon, with no need to express u through the eta-scaled mixed columns or assume their higher-order coefficients vanish. Protecting the column is the essential reason (7) is exact.

Choose finite sufficiently small nonzero eta, if needed, realizing the earlier first-external derivative full rank, and then sufficiently small finite nonzero epsilon. Since the old/core and cross pivots and all corner relation columns have the leading independent limits in the true cross cokers, and these cross cokers are fully used (equality (1)), the limit of the enlarged tangent span as epsilon tends to zero at this eta is exactly the direct sum
    old true tangent span + whole new core + both FULL cross summands.
The normalized corner relation columns and baseline pivot columns provide a basis attaining this limit; the old relations remain exactly zero. This limit is valid even for a defective old tuple (use a basis of its true old span). The dimension is precisely the enlarged total tangent parameter count minus e_old. In particular its intersection with the old core is exactly the old tangent span. As Lambda is outside that old span, a nonzero completed-column minor ensures it is outside the actual enlarged span for sufficiently small finite epsilon.

By (7) and epsilon≠0, u⊗f_l must then be outside the actual enlarged tangent span: otherwise subtracting (7) would put Lambda inside it. This is the required unused detection direction in the FULL enlarged quotient, although neither cross coker has an unused coordinate. It comes from the OLD core.

## 7. True defect descent and eventual result

At the finite tuple of §6 all old relations are still exact, and the entire corner kernel has been eliminated by the earlier two-scale rank proof. Change the C factor of the old mark corresponding to u=u_i to c_i+tau f_l, all other factors fixed. The derivative of the fixed true old dependency relation coefficient vector is exactly u⊗f_l: only its own A and B arms depend on the varied C factor. The old relation had actual zero value at tau=0. Since the derivative lies outside the actual enlarged tangent span by §6, the standard nonzero rank-minor argument (adjoin its relation column divided by tau to a span basis) gives a rank increment at sufficiently small finite tau. Hence the enlarged generic defect is at most e_old-1. This is the same true third perturbation as in the strict-leading theorem, now supplied with the old-core bilinear correction instead of a spare cross row.

Repeat at each compatible increment (p,q); all parameters s,s',D, thresholds remain fixed. If the generic defect is positive it decreases by at least one, and if zero the earlier conditional recurrence preserves it. Thus the explicit finite starting defect bound in §1 proves unconditional eventual independence in every residue class under the stated protected-column gate. No finite seed or exact rank scan is needed.

For the exceptional unequal split s'<A-1, the elementary protected-whole-column construction in §4 would require more ordinary per-row pivots than exist. This is a genuine limitation of this proof, not a defect of the secant variety. It remains to protect enough rows or obtain a different exact higher-order old-core transfer. No claim is made for that exceptional zero-leading regime (nor its transposition) in this note.
