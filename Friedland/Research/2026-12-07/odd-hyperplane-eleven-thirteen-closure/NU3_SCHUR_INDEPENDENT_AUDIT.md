# Independent audit of the nu=3 hyperplane-stabilizer Schur theorem

2026-12-07 JST. This is a paper-level review of `nu3_schur_hyperplane_span.md`, checked against the full actual equations in the inherited extended-core and nu=1 notes. I found no mathematical gap in the stated u>=2 family-spanning theorem. The audit does not assert Lean acceptance, optimal three-row stack rank, all odd-axis closure, or literature priority. No additional broad numerical scan was performed.

## 1. Statement and dimension bookkeeping

Let

\[
u\ge2,\quad a=4u+3,\quad h=2u+2,\quad
k=3u+3,\quad \nu=2h-a+2=3.
\]

The mixed core uses k actual points, shared by every head block. The generic marked products have span L of dimension k. After the mixed first arms, the core conormal has dimension a(h^2-k). Since k<a and the mixed first factors may be independent, the mixed core long-arm contributions are independent by their first factors. Each has dimension 2h-2 if L meets its ordinary matrix tangent only in its radial line. Thus

\[
Z=a(h^2-k)-2k(h-1)=16u^3+20u^2+u-3.
\]

There are 3a free homogeneous strip variables in one width-two head block and 4k=3a+3 mixed head rows. Once the homogeneous strip map is injective, precisely three Schur rows remain on the fixed Z-dimensional core. The argument establishes that the union of these actual row spaces spans the core dual, not that every new block removes three independent dimensions.

## 2. The pointwise-hyperplane stabilizer lemma is valid

Fix nonzero alpha in A*, beta in B*, chi in C*, and their kernels. Let a nonzero subspace N of A* tensor B* tensor C* be invariant under the invertible maps fixing the three hyperplanes pointwise.

Choose e with alpha(e)=1. For v in ker(alpha), the shear g_v(x)=x+alpha(x)v is invertible, fixes ker(alpha) pointwise, and gives

\[
(g_v^*-I)F=\alpha\otimes F(v,-,-).
\]

If some contraction F(v,-,-) is nonzero, invariance and subtraction put a nonzero alpha tensor G in N. Otherwise every contraction along the hyperplane vanishes and the original F already has that form, since A/ker(alpha) is one-dimensional. Repeating in the B and C factors yields a nonzero scalar multiple of alpha tensor beta tensor chi in N. The same argument works for inverse pullback because the group is closed under inverses.

No assumption about a torus decomposition, coordinate monomials, or independent mixed long-factor lists is used. In particular k>h is not a problem for this lemma.

## 3. The restricted-mark open has the correct generic core dimension

Constrain all marks by x_l in ker(alpha), y_l in ker(beta), z_l in ker(chi). This is one irreducible product of linear spaces, with the nonzero-factor condition an open.

Independent mixed first factors exist because

\[
k=3u+3\le4u+2=a-1.
\]

For a fixed label l, put T_l=B tensor z_l+y_l tensor C. Its intersection with ker(beta) tensor ker(chi) is exactly

\[
\ker(\beta)\otimes z_l+y_l\otimes\ker(\chi).
\]

Therefore projecting the restricted product space modulo T_l gives

\[
(\ker(\beta)/\langle y_l\rangle)\otimes
(\ker(\chi)/\langle z_l\rangle),
\]

of dimension (h-2)^2. The other k-1 product images can be independent whenever

\[
k-1=3u+2\le4u^2=(h-2)^2.
\]

For each fixed label, distinct product basis elements in this quotient exhibit a nonzero minor. Each label condition is therefore a nonempty open of the same restricted mark parameter space; their finite intersection is nonempty. This yields simultaneously dim L=k and L intersect T_l equal to the radial line for every l. The independent-first-factor open is compatible with these long-factor conditions.

Consequently the restricted family retains the exact unrestricted generic value dim K=Z. This step is essential. A detector on a family with a larger core kernel would not alone witness the unrestricted theorem.

The u=1 failure identified in the source is real: then k-1=5 exceeds (h-2)^2=4. One cannot silently include a=7 by this same argument.

## 4. The nu=1 detector extends to nu=3 without losing its obstruction

Set s=h-1=2u+1, so a=2s+1 and s>=5. Use the actual universal-border monomial tails with s-1 reserved coordinates, one star coordinate, and one extra coordinate E. Every pure E-tail is zero.

The pure radial equations solve all reserved strip/corner variables and leave, in each slice,

\[
v_i=p_i(\mathrm{star}),\quad p_i(E),\quad q_i(E),
\qquad q_i(\mathrm{star})=t_i^{-3}v_i
\]

in the homogeneous problem. Partition the slices into u groups of four and one group of three. Each four-group has a star point and two E pair points; the three-group has a star point, an E pair, and an E singleton. This uses exactly 3u+3 actual mixed points.

The star rows have columns (1,t_i,t_i^-3,t_i^-1). Their group ranks follow from the generalized Vandermonde argument in the source: after rescaling columns, the functions are X^3,X^4,1,X^2, and a nonzero polynomial in their span cannot have four distinct positive roots because its X coefficient is zero. Each E pair has independent 2-by-2 systems for p(E) and q(E). The last E singleton gives two independent rows. Thus all 3a strip variables are killed. The total surplus is three rows.

Choose nodes 1,2,3 in the three-group, alpha values (1,-1,0) there and zero elsewhere. Then alpha annihilates not only the star group sum but also the E pair vector and E singleton vector. Choose beta to select the Y reserved power s+1 and chi to select the Z reserved power 4. They both annihilate star and E. Hence the entire detector specialization belongs to the same hyperplane-restricted mark family of Section 3.

The inherited divided-difference functional is used within its actual interpolation degree range: the product D_i X^(s+1) D_i X^4 has degree s+3<=2s-1 because s>=4. Its evaluation is t_i^(s+3). Therefore the inhomogeneous relation is exactly

\[
q_i(\mathrm{star})=t_i^{-3}v_i+\alpha_i t_i^s.
\]

The true mixed head equations include core-tail corrections. Both vanish for this particular tensor F_0=alpha tensor beta tensor chi because its marked long factors are star or E. They are not discarded in the general map.

The star triple's left null vector

\[
(-60/11,\ 1,\ -36/11,\ 85/11)
\]

annihilates its three homogeneous v_i columns. Its evaluation on the inhomogeneous column is

\[
(49-304\,2^s)/11\ne0.
\]

The E variables occur in separate rows and cannot cancel this obstruction. Thus a homogeneous maximal minor and an augmented detecting minor are both nonzero at this genuine factor specialization.

## 5. The open-intersection argument preserves the marked tensor

The displayed detector initially has repeated marked products and dependent mixed first vectors. That is harmless because it establishes nonvanishing of actual minors, after clearing denominators, on the restricted parameter space.

The core-dimension and independent-first-factor opens of Section 3 are nonempty on this same irreducible restricted mark space. The homogeneous-rank and detector opens are nonempty on its product with the pure-block parameter space. Their intersection is therefore nonempty. At an intersection point, the marks have dim K=Z and the fixed rank-one tensor F_0 still belongs to K, because all marks remain in the three fixed hyperplanes.

This is the correct restricted perturbation. An arbitrary unrestricted perturbation before this stage would lose F_0 from the core, and would not justify the invariant-kernel argument.

## 6. The common kernel is genuinely invariant

Fix one set of common marks P from that intersection. Define N as the common kernel, inside K, of all actual one-block Schur maps on the full intrinsic rank open. Equivalently, a core tensor is in N if it admits a conormal completion for every admissible actual pure block. This definition is independent of the coordinate minor used for a Schur chart.

The pointwise stabilizer groups fix each mixed factor individually. They preserve the core constraints, and therefore K. Their actions also preserve the pure-block family: the first-factor basis is unrestricted; the long-factor maps act on the core and are extended by the identity on the two heads. Consequently they transport admissible blocks and conormal completions bijectively. The intrinsic full-rank conditions are invariant as well. Hence N is invariant under the three groups.

If N were nonzero, Section 2 would put F_0 in N. The actual detector contradicts that. Thus N=0 and the union of the actual Schur row spaces spans K* with these same fixed mixed points.

## 7. Finite stacking and unrestricted generic marks

Choose one independent row at a time from this spanning family. One may assign each row to a separate new block, because its pure parameters are independent of those of other blocks while the mixed points remain fixed. After Z blocks the retained row stack has a nonzero Z-by-Z minor on K.

To avoid any ambiguity from the moving core K, combine this minor with a nonzero core-constraint minor and the strip-pivot minors. On a fixed pivot chart these are rational functions of the actual factors; clearing the nonzero pivot denominators gives an ordinary nonzero polynomial. Thus this is a finite rank witness in the ambient factor coordinates, not only an abstract Grassmannian claim.

The cross-head commutator determinants are finitely many nonzero polynomial conditions in the independent pure bases and heads. They do not involve the mixed marks. Their opens intersect the nonzero stack and strip opens on the same irreducible pure-parameter product with P fixed. The actual full conormal is then zero.

A finite actual nonzero minor at these marks remains a nonzero polynomial on the unrestricted mark parameter space. The restricted family need not be dense. This proves family span for marks in a nonempty unrestricted open as asserted in the source.

The argument gives rank at least min(q,Z) for q blocks and hence full span for q>=Z. It does not prove rank min(3q,Z) or the optimal q>=ceil(Z/3) threshold.

## 8. Expected count and a stronger both-parity corollary

For m=h+2q and r=aq+k, the exact slack is

\[
\sigma=r(a+2m-2)-am^2=3q-Z,
\qquad a+2m-2=4q+8u+5.
\]

When q>=Z, the slack is nonnegative and strictly less than the denominator. Therefore r is exactly the expected ceiling. The theorem proves every even width from

\[
m_0=h+2Z=32u^3+40u^2+4u-4.
\]

In fact the already audited width-one bridge and old odd-grid tail give **both parities from m_0**.

Let s=(a-1)/2=2u+1, so floor(s/2)=u. The width-one bridge requires r>=s(m-u) and adds s+1 points. Its budget surplus in this family is

\[
r-s(m-u)=q-2u^2-2u+1>0\qquad(q\ge Z,u\ge2).
\]

The slack of that added-point count at the next odd width is

\[
\begin{aligned}
\sigma_1
&=(r+s+1)(a+2(m+1)-2)-a(m+1)^2\\
&=5q-Z+4u+5.
\end{aligned}
\]

It is nonnegative for q>=Z. It is strictly smaller than the next denominator 4q+8u+7 exactly when

\[
q\le Z+4u+1.
\]

Thus the width-one bridge covers all following odd widths for q=Z,...,Z+4u+1 at exactly the expected rank. The old odd-grid tail begins at

\[
M_{\rm odd}=\frac{a(a-2)^2-(a-2)}2
=32u^3+40u^2+12u+1
=m_0+8u+5.
\]

At q=Z+4u+2, the following odd width is exactly M_odd. Hence the new bridge ends at M_odd-2 and the old odd-grid tail starts at the next odd width, with no gap. Every even width is already supplied by the Schur theorem.

Consequently, for every a=4u+3>=11 and every integer m>=m_0, both parities have the literal tangent span at R_a(m), hence the original bounded integer witnesses. This is a uniform corollary of the new Schur-family theorem and the two stated inherited geometric theorems. It still does not settle the unbounded pre-tail region.

At q=Z+4u+2 the width-one count has slack equal to its denominator, so it is one point too large. The old grid result is genuinely used at that boundary; the ceiling gate cannot be suppressed.

## Scope

The theorem passes this independent paper review under its explicit hypotheses. The new invariant-family argument is substantive, but no claim of literature novelty is made. It supplies a safe cubic-onset tail for a congruence class of unbounded odd first dimensions. It does not give the desired uniform pre-tail seed certificates, general rectangles, optimal three-row joint rank, or a verified Lean proof.

## 9. Final audited improvement: three independent rows in the first block

A refinement of the actual three-group detector improves the safe count to q>=Z-2. This is independent of any claim that every subsequent block removes three dimensions.

Keep the three-group nodes (1,2,3), but change alpha there to (1,1,-2). Use one star mark with first vector (1,1,1), and two E marks with first vectors

\[
x_P=(1,-1,0),\qquad x_Q=(2,0,1).
\]

All three first vectors annihilate alpha. Keep the other groups and the covectors beta, chi unchanged. Let epsilon_E be the E coordinate covector, and use the three core tensors

\[
F_0=\alpha\otimes\beta\otimes\chi,
\quad F_C=\alpha\otimes\beta\otimes\epsilon_E,
\quad F_B=\alpha\otimes\epsilon_E\otimes\chi.
\]

All three remain in K for every hyperplane-restricted set of marks. For F_C, alpha annihilates every mixed first factor and beta annihilates every mixed second factor; these two conditions alone kill all three tangent arms, even though epsilon_E need not annihilate the third factors. The corresponding argument uses alpha and chi for F_B. Thus the perturbation retains all three test tensors, not only F_0.

### Exact homogeneous ranks and surplus rows

The star triple still has rank three and one surplus row. For the E variables, the four p rows are x_P, t*x_P, x_Q, t*x_Q, with a three-dimensional column space; their left null vector is

\[
(8,-4,-3,1).
\]

The four q rows are x_P, t^2*x_P, x_Q, t^2*x_Q, likewise of rank three; their left null vector is

\[
(64,-16,-27,3).
\]

Direct multiplication gives zero on all three columns in both cases. For example the first p column is 8-4-6+2=0, and the first q column is 64-16-54+6=0. The remaining two columns are immediate. Rank three follows from the displayed distinct-node systems, so each null vector spans the respective one-dimensional left kernel.

### The actual three-by-three detector matrix

For F_0, the star surplus evaluation becomes

\[
D_0=\frac{49+304\,2^s-1458\,3^s}{11}\ne0.
\]

Its numerator is strictly negative for s>=0 because 1458*3^s exceeds 304*2^s+49. The E corrections vanish for this tensor.

For F_C, the radial inhomogeneity is zero because every pure E-tail is zero. Only the p-head correction at an E point remains. The two relevant values are 1-2^(s+1) at P and 2-2*3^(s+1) at Q. Consequently the p surplus evaluates to

\[
D_C=-4(1-2^{s+1})+(2-2\,3^{s+1})
=4\,2^{s+1}-2\,3^{s+1}-2\ne0.
\]

This is negative for s+1>=2, since 3^(s+1)>2*2^(s+1). The star and q surplus rows evaluate to zero on F_C.

Similarly only the q-head correction remains for F_B. The two values are 1-2^4=-15 and 2-2*3^4=-160. Hence

\[
D_B=-16(-15)+3(-160)=-240\ne0.
\]

The star and p surplus rows vanish on F_B. Thus the three surplus rows on (F_0,F_C,F_B) form a diagonal matrix with entries D_0,D_C,D_B, all nonzero. This is an actual rank-three Schur witness.

The same restricted-open argument now gives marks with the exact core dimension, independent first factors, a rank-three first block, and an F_0 detector. The pointwise-stabilizer argument for family span remains unchanged for the new alpha. All these properties are simultaneous on the same irreducible restricted parameter space.

Select the three independent rows of the first block. Thereafter family span supplies at least one new independent row from each fresh block until the entire Z-dimensional dual has been obtained. The required number is

\[
1+(Z-3)=Z-2.
\]

For q>=Z-2, the even-width slack 3q-Z is nonnegative because Z>=207 in the stated range, and it remains below the denominator. Thus the expected rank is still exact.

### Final both-parity threshold

The width-one budget and next-ceiling calculations of Section 8 remain unchanged. The lower endpoint is now q=Z-2, where their budget surplus and next slack are still positive. The exact gate remains q<=Z+4u+1, after which the old odd-grid tail begins with no missing width.

The strengthened uniform conclusion is therefore

\[
\boxed{
\operatorname{Spans}(a,m,m,R_a(m))
\quad\text{for every }a=4u+3\ge11,
\quad m\ge L(a),
}
\]

where both width parities are included and

\[
\boxed{
L(a)=h+2Z-4
=32u^3+40u^2+4u-8
=M_{\rm odd}(a)-2a-3.
}
\]

Examples are L(11)=416, L(15)=1228, and L(19)=2696. These are consequences of the uniform identities, not new finite Jacobian tests. The pre-tail region, the optimal three-row rank law for later blocks, the full assigned parent, and geometric Lean verification remain outside the conclusion.

This is the final frozen audit. No further parameter search or broad arithmetic run was used for this refinement.
