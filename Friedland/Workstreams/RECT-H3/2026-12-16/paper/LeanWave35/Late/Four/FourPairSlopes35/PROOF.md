# Completely independent directional slope witnesses

The lower sheet pair and the upper sheet pair may start with wholly
different slope lists. This includes collisions inside the starting
lists. Only the twin injection, the middle subspace and its projection
must be shared, in addition to the dimensions and the conventions
for the perturbations. No common point in any nonlinear family of
coincident labels is needed.

Fix a starting H test, with frozen middle and third vectors. The
operator `hMove` acts on a pair of bilinear sheets. Its target is the
product of all direct rows with the comparison quotient at the original
index mask. At the original two slope lists its kernel is precisely the
untested pair space; the H hypothesis therefore implies injectivity.
Direct and comparison terms have polynomial images under every
linear functional on their fixed spaces. Since the source has finite
dimension, `Vary.universal` implies generic injectivity. Intersect
with the open of pairwise distinct entries of the combined slope list.
There every comparison available at the starting point is still
available. A genuine Missing witness kills the masked quotient.
Injectivity of the moving operator therefore implies DetectH.
The corresponding argument for G uses the original opposite mask
and its own slope lists and does not require a deletion hypothesis.
Intersecting the two resulting nonempty opens gives common injective
slope lists. This proves `slopes_meet`.

Use `common_lists` for these new common slopes. Its hypotheses are
unchanged, because the middle vectors have not yet moved and neither
deletion nor totality depends on the slopes. The resulting genuine
paired witness yields the prescribed GridSpan at rank 2m+1 by
`doubled`. This proves `separate_grid`.

For the concrete positive-deficit datum H use the middle coordinates
H.Seat ⊕ Fin δ and the projection onto the first summand. The H
regular points are the reversed Vandermonde middle columns, extended
by zero, while partner points are the individual coordinate axes of
the second summand. The marker identities are preserved by this
linear inclusion. Deletion on the first summand gives the required
gauged deletion theorem for the whole space. The G points need not be
these columns; their regular points need only lie in the first summand,
and their opposite points must span the middle space. In particular
all G twin slopes can now be put at zero when constructing a G test,
without forcing any slopes of the H witness to vanish.

Finally, `directed` requires a concrete GoalH and GoalG for one twin
injection, not a choice of simultaneous parameter values. The
arithmetic reduction `four_iff_paired` then gives `four_separate`.
Neither separate constructor is assumed to have been completed.
