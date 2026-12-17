# Owner-local coefficient fields (mathematical argument)

At the coordinate-owner specialization choose all first coordinates algebraically
independent over the rationals in the specified nonempty complex open. The
balanced incidence closure applies at every specified point, so it applies to
this one. It yields one profile, its coefficient code, and the same moving
quotient. No genericity of that code or its plane is inferred.

For an ordered tuple of distinct columns let K be the subfield of C generated
by only the first coordinates of its owners. In every sampled column the owner
matrix is over K. If its rows are independent over C, their rank over K is the
same: both ranks are determined by minors of the same matrix. Gaussian
elimination over K gives a nullspace basis over K; its scalar extension is
a basis of the complex parent annihilator, because the same pivots and free
variables solve the system over both fields. This argument uses no complex
bilinear Gram determinant.

The first coordinates of all surviving outside labels are indexed by variables
disjoint from the sampled owners. They are algebraically independent over K,
by disjointness and clearing denominators in any proposed relation. The cuts
of the parent annihilators, unlike their parent bases, may depend on all marks.
Consequently the arbitrary-cut evaluation theorem (8) with the true sum of
Grassmannian dimensions applies to those very cuts. The field is allowed to
vary with the sampled tuple. The final expected rank sums numerical ranks, not
vectors defined over a common field, so this dependence does not affect the
averaging.

This note concerns the evaluation connection after specialization. It does not
prove the generic mixed incidence, the required joint parent-form rank for
every format, the real-to-complex transport of all geometric branch bounds,
or official H3. See the checked source inventory for the portions validated by Lean.
