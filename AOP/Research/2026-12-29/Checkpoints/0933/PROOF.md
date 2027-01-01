# Shared-radial torus annihilator and simultaneous multi-arm repair, arbitrary literal factor count and arbitrary width h

Paper-level general mathematical candidate, independent audit required. No Lean, all-AOP or arbitrary ordinary-only claim. This extends one-/two-defect primitive physical moves to unbounded simultaneous deficiencies, using a single shared irreducible family of actual pure products, not multiple unrelated radial spans. In particular the explicit theorem below gives infinite all-aux-rank marked families at arbitrary minimum dimension h and arbitrary real factor count, with genuinely mixed coordinate-line rooms.

## 1. General torus common-zero spanning lemma

Let actual core W=V_h⊗Y_B⊗Z_C⊗⊗_{m=1}^s W_m, h>=2 and all extra physical dims >=2. Choose 2K distinct row indices p_j,q_j in Y and similarly in Z (using the same symbolic labels separately in their coordinate lists). For each of K coforms choose two DISTINCT V indices i_j,i'_j; define
\[
F_j=x_{i_j}y_{p_j}z_{p_j}\prod_m w_{m,0}
+x_{i'_j}y_{q_j}z_{q_j}\prod_m w_{m,1}. \tag{T}
\]
Supports of all K coforms disjoint, hence independent. Here w_{m,0},w_{m,1} are coordinates in the literal extra actual factor, not coordinates of a fused product. Empty product=1 allowed.

Let U be their common annihilator in W. There is a single irreducible family of actual pure products contained in U and spanning ALL of U, regardless of K. Construct it on the algebraic torus of all x,z,w and all y coordinates other than p_j, with each free scalar nonzero. Define
\[
 y_{p_j}=-\frac{x_{i'_j}}{x_{i_j}}y_{q_j}\frac{z_{q_j}}{z_{p_j}}
               \prod_m \frac{w_{m,1}}{w_{m,0}}.
\]
Every pure tensor of these actual factor vectors annihilates F_j. The torus domain is irreducible; its map to W is regular there (Laurent monomials), so its image's closure is irreducible.

To prove span exact, pull any linear coform F on W back to this torus; it becomes a linear combination of Laurent monomials. Before substitution monomials are x_i y_b z_c ∏w_{m,r_m}. If b is not a p_j, the monomial unchanged, distinct from other unchanged ones. If b=p_j, its substituted monomial has y_{q_j} and exponent vector of
\[
-x_i x_{i'_j}x_{i_j}^{-1}y_{q_j}z_{q_j}z_{p_j}^{-1}z_c
\prod_m w_{m,1} w_{m,0}^{-1} w_{m,r_m}.
\]
Because q_j all distinct and disjoint from p's, equality between two substituted monomials requires same j from their y coordinate, then same c,r_m,i from each separate exponent group. Hence no equality between distinct substituted monomials. Equality to an unchanged monomial requires all negative exponents cancel in every actual variable group. In Z this forces c=p_j (since q_j≠p_j), in every W_m it forces r_m=0, and in V it forces i=i_j (since i'_j≠i_j). Then exactly the two literal terms of F_j have the same substituted monomial with opposite sign. No other collisions: all case statements refer to exponents in separate actual factors' Laurent polynomial ring. Laurent monomials are linearly independent, so the ONLY linear coforms vanishing on every actual torus pure product are linear combinations of F_j. By annihilators the family spans U, as asserted. This proof works over C and any characteristic for the Laurent argument (we use characteristic zero). It requires no independent generic linear subspaces, no generic evaluation assumption on a fused product, no finite computation.

An important consequence: suppose a finite collection of subspaces L_α each satisfy L_α+U=E_α, with L_α⊂E_α. If other currently chosen radial vectors all lie in U and each L_α+current radial span still proper in E_α, a common new pure product from the SAME torus family can increase all of their ranks by one simultaneously. Indeed for each α, the inverse image of this proper linear span is a proper closed subset of the common irreducible torus (since family spans U, which isn't contained in that span). Finitely many proper closed subsets cannot cover it. Repeat for any number of shared radial labels. This is stronger than merely claiming zero-set pure products span separately; it supplies actual simultaneous choices.

## 2. Abstract multi-deficiency ordinary/auxiliary insertion theorem

Consider another actual factor D decomposed into physical coordinate lines. In the marked tangent problem, suppose a common core pure radial span S_0 is supplied by all ordinary core marks and all D-direction auxiliary fibers. On each physical line the ordinary core tangents and other-direction auxiliary arms belong to that line (ordinary radials also reach all lines), so actual span on the line is local core span + common S_0. Given K=g h total missing dimensions, partition the K literal coforms (T) into groups of size h, one per missing V_h-direction auxiliary arm. Assign a disjoint set I_α of coforms to every deficient line α (size a_α>=1), all K coforms assigned. Other lines may be full already.

Suppose one can witness actual pre-radial local span L_α of every deficient line, with:
- L_α lies in E_α={F_j=0,j∈I_α};
- L_α+U=E_α (equivalently evaluation of other coforms from L_α surjects onto C^{K−a_α});
- all bare ordinary radial labels are in U; those from its own line already in L_α and independent, those from other lines (or other fixed supplied radial labels) independent modulo L_α, or any precisely counted independent subset suffices;
- number of remaining common free radial labels equals the remaining dimension gap to E_α simultaneously for each designated line (counts can be different before the fixed labels).
These are real local/spanning conditions, not a claim they always hold. By §1 choose the common remaining actual pure radial labels simultaneously to fill precisely each E_α. If the fixed bare own labels were independent and remaining selected radial labels independent modulo that local L_α as above, S_0 has full label rank. For other unaltered full lines, their own actual full-rank conditions may be imposed by nonempty rank opens on the SAME original coordinate-support parameter space, if witnessed separately; the combined repair witness is also nonempty-open on that space and does not force its particular torus specialization on those other tests.

Now choose the i_j in each h-coform group to be all h distinct V coordinates. Insert each missing actual V_h-direction auxiliary with D-mark the sum of distinct physical coordinate basis vectors of the lines containing its group's coforms. Set its B,C factors to each be sum of the p_j coordinate basis vectors of just that group, and all extra W_m factors to e_0. Then on that arm's own V variable v, evaluation by F_j is v_{i_j} for j in its group, zero for any other group (unique p_j and q_j indices). This is literal single V_h fiber across multiple split lines, not independent cross-slice vectors: its D factor is one actual vector and B,C,W factors stay the same in all its occupied lines. Projection to the combined actual cokernel of deficient lines yields an identity block of h columns for that arm, even if multiple group coforms are assigned to the same line. Thus g missing actual arms fill all K remaining quotient directions simultaneously. No artificial independent recipient evaluation matrices; each comes from the same physical tensor product fiber. This is a true multi-deficiency repair, arbitrary h,g, abstract pending a concrete witness of its L_α conditions.

This also covers the two-line loss2 case h=3,K=3,a_D=1,a_Q=2: inserting the one private arm entirely into D first fills 1; moving that arm into D+Q fills the two further real directions by explicit coform projections. Unlike an ordinary owner, it contributes nothing to common radial S_0 and may move freely.

## 3. Concrete all-width/all-order explicit marked perfect family

Use actual original dimensions
\[
 (h,B,C,w_1,\ldots,w_s,D),\quad h\ge2,\ D\ge h,\ h\mid D,
\]
all w_m>=2. Let P=B C∏w_m, core ambient hP. Put G=(h−1)+(B−1)+(C−1)+∑(w_m−1) (each ordinary core point tangent width G+1; original ordinary tangent width D+G). Choose integers t>=0,k>=D−1 with both B,C>=D t+2D. Mark ordinary count s_ord=D t; private V_h-direction aux count u=D k+D/h. Set
\[
H=Gt+hk+1,\quad Z=hP-H,\quad v_D=Z-Dt\ge0.
\]
This defines D-direction auxiliary population v_D; all other original aux counts zero. Also require enough spare coordinate product cells, namely
\[
 (B-Dt)(C-Dt)\prod_m w_m-2D\ge k-(D-1).
\]
The theorem: actual marked span is FULL ambient h P D. It is perfect because s_ord(D+G)+h u+D v_D = D[s_ord+H+v_D]=D hP. Therefore all raw columns jointly independent. Moreover decreasing any or all of these ordinary/aux populations while holding dimensions fixed yields expected independence by taking subsets of actual whole owner tangent/fiber blocks, and increasing all populations yields full span by inclusion. In particular ALL V_h-aux counts with the displayed s_ord,v_D are exactly classified by this family anchor. No grouping of distinct physical factors into one varying factor.

### Explicit local construction

Use all D physical coordinate lines, t ordinary marks in each. Assign distinct B-head and C-head labels among ALL Dt ordinary marks (both lists independent), with their actual bare core radials at corresponding coordinate pairs; extra W_m marks e_0 in every ordinary. All ordinary V_h marks nonzero and pairwise nonparallel within each line (possible h>=2). The ordinary core tangent columns within one line are independent, dimension t(G+1). To see this, view the tensor as direct sum of V_h spaces over the literal grid of other factors. Each ordinary contributes its full V_h fiber at its own coordinate grid and one copy of its V_h mark along each single-factor neighbor. Distinct own grid labels differ in at least the two physical B,C axes, so no other owner hits an own-grid block. Neighbor stars can intersect only at the crossed B,C pair, involving at most two different owner labels (B and C lists have distinct heads); their V vectors are independent. Changing any other actual coordinate causes no extra intersection with distinct B,C heads. Thus the claimed actual tangent dimensions, with no arbitrary linear-space assumption.

Let K=D coforms (T) on 2D free diagonal B,C coordinate pairs completely outside ALL ordinary head labels. Partition them into D/h groups of h and let i_j run through all h cyclic coordinates within each group, i'_j the next coordinate cyclic (always different). Assign exactly one coform F_α to each of D lines α. Temporarily remove D/h private aux arms, leaving k private V_h fibers on each line. On line α place D−1 private V_h arms at the actual coordinate f-cell of every other row coform F_j (B=p_j,C=p_j, extras e_0). These arms independently evaluate every other F_j while annihilating F_α. Place remaining k−(D−1) coordinate arms in distinct spare cells in free×free B,C and actual extra grid, avoiding all f- and g-cells in coform supports (possible by gate). All private arms in a line have disjoint support and free B,C, so independent h columns each and disjoint from that line's ordinary tangent span (which always retains at least one own B,C head). Thus its pre-radial L_α has actual dimension t(G+1)+hk. It annihilates its own F_α and surjects in coform evaluation onto all other rows via designated f-cell arms. Thus L_α+U=F_α^⊥.

All original ordinary bare core radial products lie in U (head coords), with the t own independent inside L_α and all other (D−1)t independent modulo L_α: they use both B,C heads outside this line's head lists, not in any ordinary local support nor freefree private arms. Therefore the deficit to F_α^⊥ after adding all ordinary bare radials is exactly
\[
 hP-1-[t(G+1)+hk+(D-1)t]=Z-Dt=v_D.
\]
Use §1's single irreducible pure family to choose the v_D remaining actual D-direction auxiliary core pure products simultaneously for all D lines. Their D-direction fibers extend every physical line by these radial tensors. After these chosen radial labels, every physical line is precisely F_α^⊥; S_0 of all Z pure radial labels independent by the preceding modulo-L argument. Current original marked span is direct sum across D distinct physical lines, rank D(hP−1), with exactly D actual deficiencies.

Finally reinsert the removed D/h V_h private arms spanning across their respective groups of h true lines, exactly as §2. Each arm fills h deficiencies via its actual V_h-coordinate evaluations, so total D-dimensional residual cokernel is filled. This is a literal constructed full tangent/marked span. No assumption of freely choosing unrelated target matrices, generic dense vectors, or independent copies of shared radial labels. All actual columns count gives perfection, so together with raw upper the actual generic rank equals full ambient.

### Genuine coordinate-line obstruction, parameterized examples

When also h divides G, the perfect target cannot be attained by a same-sign coordinate-LINE specialization of D, for any ordinary/private-aux allocation. Indeed each such physical line raw quotient room H−G t_α−h k_α≡1 mod h, never zero. Sum rooms0 in perfect total, so a same-sign specialization would require every room0, impossible. The common-radial multi-arm construction above is genuinely non-coordinate for these prescribed marked profiles (though other split schemes may overlap). It is an obstruction to this proof method, not to the generic result.

Arbitrary h,D with h|D, any number of extra actual factors of dims>=h, arbitrarily growing B,C satisfying the above bound and h|G can be chosen (one residue of C mod h). With t>=0 fixed or growing, k=D−1, take B,C sufficiently large to make v_D>=0; all hypotheses explicit and automatically spare gate holds. Thus true arbitrary minimum h, arbitrary physical order, multiple varying widths, and unbounded simultaneous repairs D/h. A particularly simple h=3,D multiple3, t=3,k=D−1,B=C=6D, no extra factors, gives G=12D, H=39D−2, s_ord=3D, v_D=108D²−42D+2, u=D(D−1)+D/3. No new rank enumeration. These are marked-node exact family inputs suitable for recursive ordinary proof, not an assertion that those original ordinary-only formats are solved.

## 4. Relation to previous results and scope

Fixed-eight-cube primitive multihomogeneous proof used a single private family and UFD gcd to span a common annihilator. The present Laurent collision argument achieves many independent coforms simultaneously in a single irreducible torus pure family, arbitrary factor count and arbitrary K; concrete marked family uses elementary local diagonal support and actual multi-arm insertions, no external design theorem or numerical witness needed. Negative/upper signed Hamming normal-density results remain separate. When a general recursive marked node lacks the local support conditions, one must still prove its true local ranks or choose another geometry. This is a genuine addition to the marked induction, not universal AOP. No Lean or H3 modifications.
