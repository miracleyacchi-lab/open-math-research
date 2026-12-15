# G67-V/S: removing the shared-token gate and splitting one-dimensional packets

**M, over the complex numbers.** This is a sufficient graph theorem for the **original** rectangular tangent problem. It does not assert that the required graph always exists. The two new ingredients are vertical dominance (no global common-line or token incidence condition) and a genuine split of the last one-dimensional packet by individual evaluations.

Use G49–G53 notation from the source commit fc4491bbedbd05bc0d8fc3bcf819d26e5ab588f9. The distinct local variable d below is residual dimension per evaluation, not E minus L. All maps are over characteristic zero.

## 1. Input and conclusion

Let A,B be the two smaller dimensions in either order and C the largest. Use the H3 critical R and L. Give source h among A sources a positive integer M_h < B of labels with sum R, and let K_h=B−M_h. Take full destinations F_h not containing h with

    f_h = sum_{j in F_h} (K_j−1) ≤ M_h−1,    d_h = M_h−1−f_h.

Use one of the following rules for each source:
* Plain: discard all its remaining derivatives.
* Single: assign its residual derivatives to one target g outside F_h and h. Count x_hg=M_h min(d_h,K_g−1). For this donor require the single-target local tests below.
* Split: d_h=1, M_h≥3. Order its labels. Give each a destination outside F_h and h, or a waste color. The final two labels have the same color, and if retained this color is different from that of the preceding label. Let x_hg be the number p of labels given g. Require K_g≥2 for every retained color. In particular there may be arbitrarily many partial destinations per split source. Any partition with at least two nonempty colors and one color occurring at least twice admits this ordering (waste counts as a color).

Otherwise set x_hg=0. For each target g delete its own and full-incoming labels, leaving sources J_g={h ≠ g : g not in F_h}, with residual third length

    ell = C−M_g−sum_{h:g in F_h} M_h.

If ell≤0 there is no further target condition. Otherwise put K=K_g and require

    M_h ≥ K for h in J_g,     sum_{h in J_g} (M_h+x_hg) ≥ K ell.

**Single-target tests.** Write M=M_h, d=d_h, n=M+x_hg=K lambda+r, 0≤r<K. Require the G49/G50 ordinary-plus-derivative ranks K lambda at private length lambda and, when r>0, n at length lambda+1 together with the G50F augmented rank min(n+dim D,K(lambda+1)) in the last slot. Here D is the projected full kernel in the common-functional specialization. In the fractional case M>K necessarily. It suffices to certify these local ranks with the free normalized Y,W of G49. These are numerical local tests, **not** assumptions of simultaneous quotient compatibility. In particular G49A, G51D and G52A (§3 of G52) supply them for mixed M_h in {m,m+1}, m≥B/2, except the isolated square d=1, M=K odd, two-slot obstruction, which this single rule excludes. The ordinary d=0 case and d≥K−1 full case need no extra test. G66-C/F/U or another certified local bound may also supply a test where it reaches the specified rank. Diagnostics are never counted as tangent rows.

**Conclusion.** Under the displayed hypotheses the R actual tangent spaces generically span dimension ABC, and the H3 integer-grid witness exists. There is no graph acyclicity, shared-token coloring, global stack-surjectivity, or fixed-quotient transversality assumption beyond these single-source tests. In particular, the split rule does not require any additional local tests.

## 2. True rows and quotient maps, before any specialization

Take independent surjections P_j from the B-space to V_j of dimension K_j and bases y_ji of U_j=ker P_j. This is an irreducible family: on the charts of the product of full-rank matrix spaces the basis choices are products of general linear groups. All third vectors z_hi are free. Put first factors e_h+δv_hi. At δ=0 retain the R independent middle-first directions with free third factor (the C-arms) and quotient them out. This leaves the direct sum of V_j tensor the C-space. As in G49 and G53D the B-arm gives V_h tensor z_hi, the ordinary rows give P_g y_hi tensor z_hi for g≠h. Subtract the B-arm with middle direction y_hj at i from the C-arm with third direction z_hi at j, then divide by δ. Its limiting components are

    (v_hj,g − v_hi,g) P_g y_hj tensor z_hi,     j≠i.

These are actual row operations before taking the limit.

Fix h and suppress h on its labels. Use v_if=t_i at every full destination f, with all t_i distinct. Use ε v_ig on partial destinations, zero elsewhere. Divide each difference at i,j by t_j−t_i. Modulo the ordinary directions at the full destinations the full normalization is the map

    (u_j)_{j≠i} ↦ (sum_{j≠i} u_j P_f y_j mod <P_f y_i>)_{f in F_h}.

Its matrix is independent of slopes. Its generic rank is f_h: to see nonemptiness for this source alone choose P_f|U_h with a common first functional gamma taking value one on the y_i, and remaining rows independent together with gamma. The normalizing map has kernel W_i obtained by omitting coordinate i from W=ker[ones;remaining rows], a d_h-plane. In general W_i is simply the actual kernel of the displayed map; **no common W or gamma is imposed generically**. Each full pivot and a basis of W_i are rational on an open chart.

Use full pivots at ε=0 to obtain V_f tensor z_i, including the ordinary row. For u in W_i subtract the full ordinary components, divide by ε, and retain on partial destinations the row with components

    sum_{j≠i} u_j ((v_jg−v_ig)/(t_j−t_i)) P_g y_j tensor z_i.       (1)

This reduction is valid even if the full rows are not independent across evaluations: only a span inclusion is needed. Remove each target's own and full incoming third span, generically of the dimension specified by ell. At a single target the exterior z_i project freely to the quotient since none is among the removed labels. Nonzero rank conditions below use this actual rational reduction.

## 3. G67-V: lift from a single special fibre, not simultaneous specializations

Fix one pair (h,g). At a common-functional specialization **only for h** take P_h, P_g and the full P_f so the G50B flags hold: gamma and all remaining rows restrict independently to U_h, and pi=P_g|U_h has rank K, maximal rank on the full kernel W0, and (pi,gamma) has rank K+1 when M>K. Such maps exist by the source budget and M≥K: choose restrictions first, P_g independently generic, and extend to the B-space. For no full receiver use an auxiliary gamma.

The G50B change of basis realizes a normalized model Y,W for this fixed choice. For M>K first perturb to full ranks of (Y,ones) and Y|W, then rotate to take Y(W) to D=pi(W0). The pairs of maps (Y,ones) and (pi,gamma) are surjections with matching images of W and W0. Match their kernels and intersections with these planes, then lift bases of the common images and the remaining target. This gives an isomorphism taking W to W0 and intertwining the maps. For M=K use the isomorphism pi and match also the functional ones times the inverse of Y to gamma times the inverse of pi. Thus this is an actual choice of ordered basis inside the same U_h, not an independent choice of normalized entries at every target.

For a source supplying n=K lambda+r rows at this target (using the effective count above), assume the private and extra-slot tests. When r>0, project to its lambda private coordinates. On the full-rank chart the rows supported only on the extra coordinate define a rational residual r-plane in V_g. When M>K the augmented test says this plane has minimum intersection with D. The stabilizer of D is transitive on that open Grassmannian stratum. Every such rotation is realized by repeating the change of basis with the rotated Y, unchanged W. This proves dominance of the residual map with **fixed** special quotient maps. The split case and its square variant are verified below.

Here is the passage to generic arbitrary quotient maps. On the actual family of §2, trivialize the bases of kernels on an open chart near the special point, and choose row pivot and Grassmannian charts. The residual map is rational in all quotient entries P (base variables) and the parameters of h (vertical variables: basis, third labels and any free slope data), with the target quotient third coordinates treated as free. On the special fibre the differential in the vertical variables has rank r(K−r) somewhere: dominance in characteristic zero implies generic maximal Jacobian rank, since independent rational coordinate functions have independent differentials by extending to a transcendence basis and separability. A nonzero vertical minor there is a nonzero rational function of base and vertical variables. Clearing denominators and taking a nonzero coefficient in the vertical variables shows it stays nonidentically zero for generic fixed base P; the same argument applies to every necessary pivot. Hence the vertical map is dominant for generic **fixed** P. For a rank test with no fraction, simply apply nonvanishing of the relevant minor. We have not asserted that the specialization with common gamma is dense.

For a fixed g intersect the finitely many resulting base opens. At these same P, parameters of distinct sources are independent: changing a basis of U_h does not change P_h, even when h is a full destination of another donor. Thus the product of residual maps is dominant. This is why the component condition of G50B and the token condition of G52C do not enter here. The rule concerns generic fixed quotient maps, not all preassigned singular arrangements.

## 4. G67-S: splitting the last packet by a genuine determinant coefficient

At a split source, d=1. Take t_i=τ^i, v_ig=s_ig τ^i. The independent s_ig are scalars. For τ tending to zero the quotient in (1) tends to s_{min(i,j),g}. We will use a coefficient of a determinant in these scalars, not a claim that different evaluations have independent slope differences.

For each retained label i<M select in (1) the coefficient of s_{i,g_i}, where g_i is its prescribed color: this is supported at g_i alone, and its vector sums over j>i. For i=M take the coefficient of s_{M−1,g_M}, whose only summand is j=M−1. Discard waste rows. Suppose the system of these assigned coefficient rows and the unchanged ordinary and single-destination rows has full residual rank. Choose any full minor of that system. In its counterpart with the actual limiting rows take the product monomial of the selected coefficients, with separate variables for each source. The variables with index M−1 can occur only in the last two derivative rows of this source; their prescribed color is the same. Thus the required exponent forces precisely their designated choices, even if the minor uses only one or neither of them. Descending in i, all rows with higher index already have their terms forced, and no row of lower index can use a variable indexed i. Therefore the coefficient is **exactly** the assigned minor. All full-kernel pivots are independent of s and τ. This proves that the true limiting rows have full rank for some s whenever the assigned system does. No extra tangent row has been added.

## 5. Rank of a split donor at one target

Take its p>0 labels assigned to g as active. On §3's single-source specialization W is spanned by w with every w_i nonzero and sum zero. Put Y_i=P_g y_i and

    X_j = sum_{l≥j} w_l Y_l,      X_{M+1}=0.

For fixed w the transformation Y to the X's is invertible. D is the line spanned by X_1. Up to invertible row operations, ordinary plus assigned coefficient rows are:
* active i<M: X_i and X_{i+1}, each tensored with z_i;
* active i=M: X_{M−1} and X_M, each tensored with z_M;
* inactive i: X_i−X_{i+1} tensored with z_i.

Indeed the assigned derivative is X_{i+1} for i<M, and X_{M−1}−X_M for i=M. Write n=M+p. For K≥3 the generic rank at length l≥1, with chi=0 or 1 extra diagnostic X_1 tensor z_* in the final slot, is

    min(K l, n+chi).                                                  (2)

The diagnostic third vector may first be generic, then carried to the final basis vector by a common change of third coordinates. For l=1 ordinary rank suffices. For l≥2 replace X_j by η^j X_j and rescale rows separately, so in the limit each inactive row uses X_i alone. This is only a minor witness. Each X_j now occurs once or twice: the gap before a retained terminal pair prevents a third occurrence, and X_1 occurs only once before the diagnostic. Two occurrences of the same X always have distinct third labels, including the diagnostic.

**Two-slot proof independent of longer lengths.** At l=2 give each doubly used X a distinct coordinate axis, then group the singles in pairs on unused axes, truncating after 2K incidences if saturated. No two singles have the same third label: for active i<M the second occurrence in that evaluation, X_{i+1}, is a double and the active terminal pair uses only doubles. Thus each axis gets at most two independent third labels and the desired rank follows. This alone proves every required split test when M+p≤2K: in the fractional case M+p+1≤2K and the one-slot projection is full.

**Arbitrary lengths.** We give the details for l≥3 as well. Regard each doubly used X as an edge on its two third labels. These edges form paths of consecutive indices (possibly the diagnostic joined to index 1), and possibly the isolated pair of parallel edges between M−1 and M. The latter is isolated by the gap condition. Each single X_j has third label j at the beginning of a path or at an isolated vertex: there is no preceding active index producing a second occurrence of X_j, and it is not a member of the terminal pair. Thus distinct singles are on distinct components. Identify their X vectors in pairs, joining paths at their starts; this is an allowed specialization for a rank witness. If one single remains put its path last, oriented so the single comes at the end. Order the parallel pair first if present, then the path edges consecutively. Nonconsecutive edges have disjoint endpoints.

Take the first N=min(K l,n+chi) incidences in this order, so there are J=floor(N/2) complete edges and possibly a final single incidence, which may be one endpoint of a truncated edge. Let u=floor(l/2). Assign the first min(J,uK) edges cyclically to coordinate axes 0 through K−1. Edges on the same axis are not consecutive and hence have distinct third labels, at most 2u. If J<uK the last single, when present, takes the next cyclic axis, giving independence. This settles even l too.

For odd l=2u+1 and J≥uK put r'=J−uK≤floor(K/2). Each axis has a base set of l−1 distinct third labels. Two different axes cannot have identical base sets except when u=1 and the two axes are the parallel pair: otherwise their two matchings on a common endpoint set would be a union of alternating cycles, impossible for paths plus one parallel pair. Match r' disjoint pairs of axes, avoiding the exceptional pair (possible for K≥3). Give each extra edge the sum of the axes in its matched pair. In the quotient by the base span, each axis has dimension one, represented by a functional vanishing on its base third vectors. For matched axes these two functionals are independent for generic z, since their index sets differ. The added edge has two endpoints disjoint from the base except that the first extra edge can meet the last base edge in one endpoint. With no overlap, the two generic vectors give a nonsingular two-by-two evaluation on these functionals. With one overlap, that endpoint lies on just one base axis, so its projection to the matched pair is still nonzero, and the other endpoint is free. All these finitely many nonzero conditions hold together. A final singleton, if present, goes to an unmatched axis: if r'≥1 it cannot meet the base, and if r'=0 choose axis 0 as it can only meet the last axis K−1. This proves (2) for all lengths. The specializations used for different ranks need not agree; intersect their rank opens in the unrestricted X,w,z parameters.

When M>K≥3, (2) for chi=0 gives the private and extra ranks, and chi=1 gives the augmented test since a genuine remainder is at most K−1. Apply §3. If M=K≥3, the gap implies 0<p<K. Choose X_j forming a basis with the simultaneous two-slot tests. The p-dimensional residual R' after the private slot misses the line spanned by X_1. Choose a functional alpha' zero on X_1, nonzero on R' and nonzero on all X_j−X_{j+1}; these are compatible open conditions since none of the differences is proportional to X_1. Set w_j=alpha'(X_j−X_{j+1}), Y_j=(X_j−X_{j+1})/w_j. The w sum to zero, the Y form a basis, and alpha' Y_j=1. The row spaces above do not change. By G50B match this line and functional to D and alpha=gamma pi^{-1}. The stabilizer of D inside the stabilizer of ker alpha acts transitively on p-planes missing D and not contained in ker alpha: match bases adapted to the flag D inside ker alpha and the intersections of the p-plane with that flag. A scalar correction preserves alpha itself without changing any plane. These rotations are actual basis changes, so vertical dominance holds in this square split case too. This is not the unsplit odd square test.

For K=2 each active pair of vectors is independently a basis of V_g on a nonempty open by the explicit formulas. Remove the corresponding p whole third directions (or all remaining directions if fewer). The M−p inactive ordinary labels project freely for the purposes of rank: their original middle columns vary as part of an unrestricted basis of U_h, whose map onto V_g is surjective. Their projected third factors are unrestricted outside the removed labels. More formally the active full-rank conditions intersect the ordinary-completion open taken in the raw basis and third variables, so no fixed active vector constraint is imposed on the inactive choices. This gives exactly the stated budget M+p without needing (2) at K=2.

## 6. Pool, specialize back, and pass to the official grid

At target g remove any K=2 active slots as above. A single donor with d≥K−1 can likewise remove all M of its third labels: each ordinary plus full projected kernel spans K generically, as seen in the common-functional model by taking v_i=t_i (so it contains D and the ordinary vector, generically spanning). Cap all removals at the available length. These removals are independent generic third labels. Each such whole slot spends K rows and no diagnostic.

For the other donors with x_hg>0 allocate lambda_h private third slots, using n_h=M_h+x_hg=K lambda_h+r_h. If the private lengths fill the target, cap to fit and use full projections. Otherwise let t be the positive number of remaining common slots. For each fraction use the private projection and one extra direction in this common t-space. Section 3 gives independent dominant residual maps at the same generic P. To verify the desired pooled-rank condition is a nonempty open, first take ideal r_h-planes on consecutive coordinate intervals modulo K, concatenating these intervals from donor to donor. Each coordinate appears floor or ceiling of (sum r_h)/K times, with no donor repeated at a coordinate. Choose the shared directions on a moment curve in dimension t. Each coordinate then contributes the lesser of its count and t, giving exactly min(sum r_h,K t). By dominance the open is reached with true basis choices. Projection to the private slots adds their full dimension. Ordinary-only rows from the remaining sources can now be used one by one since P_g maps their U_h onto V_g, and decomposable rows span. Basis independence is an additional nonempty open in the same variables. This is the G49D/G51C pooling argument, now with arbitrary full-receiver incidence and the new split counts.

For each g this proves a nonzero assigned rank minor in the common irreducible family of actual quotient maps, bases, slopes and third vectors. Different g may use different specializations to show nonvanishing. Their finitely many rank opens intersect in that family, including when a split source appears at several targets. The assigned rows have single-target support, so the assigned rank is full. Apply §4 to the combined minor; choose nonzero τ, then nonzero ε, then nonzero δ preserving a full minor at each step. Thus the original R tangent spaces span ABC. A full ABC-minor of the original polynomial tangent map has degree at most 2ABC and is not identically zero. Repeated univariate interpolation yields a nonvanishing assignment on {0,...,2ABC} for all coordinates, exactly the official H3 witness for these inputs.

**O.** This removes the common-functional graph restriction, not the requirement of an actual scalar layout with the indicated types of sources and local ranks. A source with d≥2 may still need several partial destinations, and a d=1 source might require entirely distinct colors with no final pair. No claim is made for arbitrary fixed nongeneric quotient configurations or for unrestricted H3.
