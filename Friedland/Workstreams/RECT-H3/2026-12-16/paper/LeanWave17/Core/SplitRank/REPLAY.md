# Separating one occurrence by a diagonal rank argument

Compile AxisSplitCoordinates, AxisSplitDiagonal, AxisSplitPadding,
AxisSplitStack with the prior Wave16 AxisUniformGrid stack, Lean
4.33.1 and matching mathlib on LEAN_PATH:

    lean -M3800 -j1 -DwarningAsError=true --root=. -o N.olean N.lean
    LEAN_NUM_THREADS=1 lake env leanchecker -v N

M: Fix a common finite-dimensional complex vector space V. Suppose
that every index i has a stack of l subspaces K(i,t), all of
codimension at most s, whose intersection is zero. If the number
of indices exceeds binomial(l*s,s), one prescribed row of a stack
can be replaced by the corresponding row of a different stack while
keeping the intersection zero. In a failure, let P(i) be the cut
by all rows except the prescribed one. P(i) meets every K(j,row)
nontrivially except j=i. Pad P(i) to an s-plane in a space of
dimension l*s without changing these incidences. Projections along
K(i,row) followed by determinants give linearly independent
alternating forms. Evaluation on ordered subsets of a basis proves
the exact binomial bound. The padding belongs solely to the proof,
not to the tangent or Gale arrays.
C: Lean per-module kernel replay against imports, not a fresh replay
of the dependency closure. DEPENDENCIES.json records source SHA256
and recursive digest: SHA256 of source hex digest and research-child
digest strings in order, each with a trailing newline.
O: This packet alone is an abstract substitution result, not H3.
