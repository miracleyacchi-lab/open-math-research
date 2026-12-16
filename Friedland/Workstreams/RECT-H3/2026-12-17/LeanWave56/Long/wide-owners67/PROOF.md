# Projected two-owner test, in adapted coordinates

Work over a field K. Let A,B be coordinate index sets, J the exception labels. For label j the first and second marks are coordinate vectors with indices X(j),Y(j) respectively; both lists are injective. Two owners kill the row and column masks (U,V) and (S,T). The row masks U and S are disjoint and avoid every X(j); similarly V and T are disjoint and avoid every Y(j). The third vector at label j has two selected components l(j),r(j), both nonzero. Distinct labels have nonzero two-by-two weight minors.

Given arbitrary desired coordinates P(j,i),Q(j,k) for the first and second arms satisfying just P(j,X(j))=Q(j,Y(j))=0, we construct F,G on A × B such that both kill their own masks, both vanish on every exceptional radial cell, and

    l(j) F(i,Y(j)) + r(j) G(i,Y(j)) = P(j,i),
    l(j) F(X(j),k) + r(j) G(X(j),k) = Q(j,k).

The two matrices are shared across all labels. Off the union of exceptional rows and columns put both entries zero. A cell in exactly one exceptional row or column has only one prescription, and at most one of its two entries is forbidden by a mask. The allowed entry, divided by its nonzero weight, realizes the prescription. At the crossing of an exceptional row and column neither entry is forbidden. On the diagonal take both zero; otherwise the two prescriptions have an invertible coefficient matrix by the nonzero minor assumption. Solve once for the pair of entries. Injectivity ensures that this accounts for every constraint. Choosing all these entries defines the two matrices in Frame.onto.

For finite A,B,J the contraction against the first selected slice of the actual differential at (e_X(j),e_Y(j),z(j)) is

    Σ_j [Σ_i u(j,i) l(j) F(i,Y(j)) + Σ_k v(j,k) l(j) F(X(j),k)
          + d(j) F(X(j),Y(j))],

and the second has r,G,e in place of l,F,d. These are the contributions of the first, second and third arms by direct evaluation on coordinate vectors. The last summands vanish separately for arbitrary d and e. Summing the first and second slices gives Σ_j [Σ_i u(j,i) P(j,i) + Σ_k v(j,k) Q(j,k)] simultaneously for all u,v,d,e. This is Frame.tangent, not a test on a preselected finite collection of velocities.

Thus in these coordinates the dual map reaches all m(a+b−2) arm entries after removal of both radial directions at each of m labels. This numerical dimension is an interpretation for finite cardinalities, not an extra Lean finrank declaration. Passing from a fully constrained owner space to this projected calculation requires proving that an arbitrary admissible exceptional prescription lifts to the fixed ordinary and normalized tests. No such lift, change-of-basis for generic owners, or exterior specialization is taken as a premise of either Lean theorem; those are separate steps for H3.
