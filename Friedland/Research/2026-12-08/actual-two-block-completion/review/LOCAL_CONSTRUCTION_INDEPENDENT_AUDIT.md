# Independent audit of the actual two-block construction

2026-12-08 JST. Reviewed in full:
`actual-two-block-completion/local-construction/PROOF.md`, together with
Section 7 of `shared-factor-completion/allocation/PROOF.md` and the exact
pair formula in `2026-12-07/exact-pair-rectangular/PROOF.md`.

**Conclusion:** the local construction proves its stated generic
conormal dimension b+1 for every even b=2s>=6. It proves the actual
complementary-image condition needed by the cycle lemma. No substantive
mathematical gap was found. The proof concerns an already-solved format
family, and it does not establish a universal mixed-map theorem.

## 1. Counts, directions, and universal lower bound

The two-column decomposition has b+1 cells, each containing exactly s
labels. Thus its total is r=s(b+1), not a larger auxiliary collection.
The counts b U labels, b+1 V labels, one mixed label, and
(b+1)(s-2) radial-only labels add to this same r. Each full label's
actual long factors also appear in its radial arm.

The first factor has dimension four only in this local statement.
The ambient dimension is 4bc. Before the mixed long arms are added,
the exact pair theorem gives a universal conormal lower bound
3b+(b+1)=4b+1. The one mixed label adds at most L=b+c-2=3b dimensions
modulo its already counted radial arm. Therefore the final conormal
is at least b+1 at every actual tuple. The claimed construction is
an equality witness for this bound, not a dimension-count prediction.

The C long arms impose the same subspace P in every column. They do
not couple different C columns. Every other arm in the supported
construction belongs to one two-column cell. Consequently the global
conormal really is the direct sum of the cell conormals even though
the coefficients of their common P constraints are shared.

## 2. Ordinary cells

In a cell with U's mark on column zero and V's mark on column one,
the own B arm restricts the corresponding first-factor component to
one covector direction. Distinct slopes and the other own C arms
then annihilate all the other own B vectors. Including the radial
condition at its own mark kills the remaining covector because the
U B vectors span B. Thus column zero's U part vanishes. For V,
the other b pure V B vectors already span B, so column one's V
part vanishes as well.

Thereafter a radial evaluation at z=e_0+e_1 sees only column zero's
V part and column one's U part, separately in the two first planes.
No unjustified separation of the two columns is made before this
vanishing has been proved.

Each remaining component descends to a B quotient of dimension s+1.
For V there are b+1 genuine own rank-one constraints and the shared
mixed C-arm constraint v_0 tensor y_alpha: b+2=2(s+1) constraints,
which generically span the full two-by-(s+1) space. For U there are
b own pairs and u_0 tensor y_alpha: b+1 constraints, leaving exactly
one dimension. The quotient-defining B vectors lie outside the
corresponding own label list, so those projected own factors remain
freely variable. Hence these rank claims are actual-factor claims.

## 3. Final-cell elimination and dominance

The extra V mark kills the V part of its column. The mixed B arm
in the other column gives the row form (-h,u,h,v), and the same
mixed point's radial arm places h,u,v in (B/<y_alpha>)^*.

The b pure U B vectors project to a spanning list with one relation
sum gamma_j*ybar_j=0, all gamma_j nonzero. Thus

    -h(ybar_j)+lambda_j*u(ybar_j)=0

determines u uniquely from h if and only if

    h(w)=0,  w=sum (gamma_j/lambda_j)*ybar_j.

This is both necessary and sufficient: the sole relation among the
spanning projected list is exactly the consistency condition for
the prescribed values of u. There are no additional compatibility
equations hidden in this elimination.

With the U B vectors and y_alpha fixed, reciprocal slopes vary in
a dense open subset of C^b. Their linear map to w is surjective.
Consequently w varies dominantly in B/<y_alpha>, and hence also
in its further quotient by the s-2 final-cell radial B vectors.
That further quotient has dimension s+1. The V own factors and
these radial factors are independent of the U slope variables.

The b+1 projected V pairs plus the one actual condition v_0 tensor w
therefore span the two-by-(s+1) quotient on a nonempty open. This
forces h=v=0; the uniqueness just established gives u=0. The whole
mixed column vanishes. The remaining U column is precisely the
ordinary U problem, with a one-dimensional conormal.

This step proves the needed relative-position assertion; it does
not assume dominance of the entire neighboring image family in a
Grassmannian. The sole additional freedom used is the proved
dominance of the explicit compatibility vector w.

## 4. Simultaneity and the complementary images

All ordinary-cell conditions and the final-cell condition are
nonempty opens on the same irreducible space of B factors and
slopes. The final-cell nonvanishing follows from the explicit
dominant map above. Quotient bases, gamma coefficients, and inverse
slopes introduce only denominators that are nonzero on the stated
charts; clearing them gives nonzero polynomial minors. Multiplying
these finitely many polynomials is legitimate. The resulting point
uses the same r labels for every cell.

The final corank is therefore b+1. If d_pre is the partial corank
before the mixed long arms, then d_pre>=4b+1 and
b+1>=d_pre-3b. Hence d_pre=4b+1. Its two summands consequently
have their exact dimensions 3b and b+1. The mixed map has rank 3b.

Its U image has rank at most 2b-1 by the universal lower bound
b+1 after promotion; its V image has rank at most b+1 by its
source dimension. Joint rank 3b equals the sum of these bounds.
Thus both bounds are attained and the images intersect trivially.
This establishes exactly the required orientation of (25).

Switching the pair roles gives the other orientation as another
nonempty open. Both, and all cyclic copies, pull back from the
global actual-factor parameter space: the relevant first components
and all radial pairs can be freely prescribed under each projection.
The fact that different local witnesses used different supported C
patterns is harmless. Those patterns only witness that the respective
polynomials are nonzero; the final simultaneous point lies in the
unrestricted common parameter space for the supported first factors.

The audited cycle lemma then provides the scalar adjustment. Together
with the allocation lower bound, this proves k_min=a/2 in the stated
fixed-axis family a=b=2s, c=2b+2.

## 5. One wording precision and scope

In the rank-one span lemma, the condition that a first vector's first
coordinate is nonzero is open. The normalization to (1,lambda) is
then a gauge choice, absorbing its nonzero scale into its second
factor. The equation first-coordinate=1 is not itself an open
condition in the original affine factor space. This harmless wording
precision was sent to the author; the rank proof and conclusion are
unchanged.

The verification numbers quoted for b=6 are consistent: local ambient
dimension 4*6*14=336, partial rank 336-25=311, final rank 336-7=329,
and gain 18=3b. No new enumeration was needed for this audit.

This closes the control-family local condition. The separate note
`CYCLE_AUDIT_AND_EXTENSION_OBSTRUCTION.md` proves that directly extending
the same b,b+1 support condition to c<2b+2 fails by C-gradient capacity,
including an infinite perfect family where both individual promotion
ranks and joint injectivity still hold. The successful local proof must
therefore not be stated as a general resolution of shared mixed maps or
of the Friedland conjecture.
