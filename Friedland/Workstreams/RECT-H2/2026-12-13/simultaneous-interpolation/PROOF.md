# Rectangular H2. Simultaneous interpolation and a rank test for arbitrary pole count

For the two binary path families write
\[
 b=3a+g,\quad T=3u+d,\quad q=5a+2g,\quad p=4u+d,\quad p\le q .
\]
We reuse the path factorization, test selection and deformation of RectOpen.lean, the two coordinate identifications in Compression.lean, and the shared right parameter of ActualCauchy.lean. We give a sufficient condition for PartialTangent.Witness b T q p. In particular set T=c and q=p to the prescribed ceiling for the grid conclusion.

## Statement

Suppose there are integers n at least one and k nonnegative satisfying
\[
 g>0,\quad a(n-1)\le 2g,\quad un\le d,\quad k\le\min(an,g),\quad ad\le ku+4u+d .
\]
Then the local witness exists. See PoleCompression.slots_for and JointWitness.of_slot_data. In the equal-size case SlotWidth.criterion gives BoundedWitness directly. No hypothesis on the genericity of a fitted left matrix remains in this result.

## Left side

Choose distinct nonzero poles. For any distinct nonzero left nodes away from them, split the nodes into a groups of five and g groups of two. Assign n−1 distinct low nodes to each high group with all assignments disjoint. LeftRead uses the nodal polynomial identity and a constant plus simple fractions to interpolate any n prescribed values per high input. The four fixed column requirements on the reader are preserved.

Write E for evaluation and V for its inverse. Let W consist of the columns of V applied to the pole-weighted high input columns of E. Taking differences of the interpolating readers at a fixed low row yields H with H W = 1 and H zero on every fixed column. This uses g positive. Replacing V by the adjugate gives a polynomial determinant witnessing this right inverse on a nonempty open set of weights. On a possibly different sample the ordinary row projection has full stacked rank. The product of both nonzero polynomials is nonzero. At each weight in this intersection we can fit every row of a target M by adding
\[
 (M-F_0W)(HW)^{-1}H
\]
to the ordinary reader. This does not in itself prove that the fitted reader has full stacked rank.

Choose the actual right parameter and separating scalar functionals by joint_tests. Extend its nodes while avoiding the poles. Choose shared left weights with both open conditions and the separating scalar tests on the kernel of the prescribed joint repair. Fix these weights. At the fitted reader the repair is injective on the kernel of the scalar tests, by separation. At the ordinary reader the stack has full rank. On the affine line joining the two readers, each property is witnessed by a nonvanishing minor at its respective endpoint. CrossOpen.compatible and joint_chord choose a common point over the complex field. Fixed columns are preserved on this line. The extracted left matrices may now differ from the prescribed ones. Only joint injectivity with the scalar tests is needed by spans_of_free_poles. SlotLift.lean supplies this implication.

## Right side

Use one common right chart and reserve n distinct low nodes for each high block. Give these nodes weight one in that block and zero in the others. Up to nonzero row and column factors the selected matrices are Cauchy matrices. With zero constant term the numerator of the sum of n simple fractions has degree at most n−1, so n sample points already suffice. The selected rows indexed by input, pole and high block are linearly independent. Choose k of the an input-pole pairs, inject them into g output rows and extend the corresponding selectors by zero. This preserves ku independent rows. Thus rank-nullity bounds the residual kernel dimension by 4u+d. The node count in the path argument is exactly 4u+d.

## Consequences and scope

SlotWidth.penultimate_all covers c=2b−4 for every b at least 5. Above 12 use a=u=2, g=b−6, d=2b−10, n=floor(g/2), k=2n. SlotWidth.to29 covers every allowed width through b=29 by kernel evaluation of the integer tests, using BinaryExtension.to12 for the first range. For (13,20), r=23 and (a,g,u,d,n,k)=(3,4,3,11,2,4).

SlotWidth.iff_remaining identifies the exact remaining universal assertion. For example (30,44) has (a,g,u,d)=(7,9,9,17). The present rank bound requires k at least 8 and hence n at least 2, but 18>17. This is a limitation of this construction. No conclusion of failure of H2 follows. The positive-quotient problem also remains.

Compile in the order given in the workstream metadata, with Compression, Channels and CapacityWidth and their dependencies. LeftAudit prints all key axiom sets and the main theorem types.
