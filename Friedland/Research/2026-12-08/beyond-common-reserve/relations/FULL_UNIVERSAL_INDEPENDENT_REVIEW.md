# Independent review of the full universal detector

2026-12-08 JST. Reviewed integration paper:
`../FULL_UNIVERSAL_DETECTOR.md`, SHA256
`69f7dad69db5122a9c5d9836beee0f84a4d8daf27b725d26aed32c19a22a5105`.

Reviewer: the relation-incidence / eleven-slice / ordered-allocation
agent, independent of the integration author. The review also uses the
independent audits of those component papers and my separate full-text
reviews of the first-stripe and coupled eight/ten local papers.

**Result: PASS for the stated paper theorem and its quantifiers.** For
odd a>=257, positive gamma congruent to a modulo four, and the specified
epsilon, the complete geometric construction covers

    45gamma<=29a-464,  11gamma<=7a-epsilon.

In particular it covers 5gamma<=3a. This is a characteristic-zero
geometric proof, not a Lean formalization of the geometry. The result
is a sufficient universal-detection range and does not settle the
remaining smaller-width Friedland parent.

## 1. Tuple and head quantifiers

The final version correctly distinguishes the inherited low-surplus
tuple, used when gamma<=rho-2, from the paired tuple constructed when
gamma>=rho-1. An inherited generic-open result alone would not justify
specializing to an arbitrary paired tuple; the paper makes no such
specialization. In both ranges it proves the required existential tuple
statement and then transfers to an unrestricted nonempty open.

For high surplus, the paired rows and the optional three extra marks
give H0=H1 of dimension u, or a flag with dimensions u+1,u+2. Their
dimensions sum to k, and W and W0 have exactly the stated dimensions.
The number of points is `2u+3epsilon/4=k`; the output count is
`4k=3a+gamma`. No head is claimed to work for all planes simultaneously.

The final version defines its invariant bad locus using the actual
common-long-line head family. This matters: the row-span identity for
the mixed tangent spaces uses common extended long factors within each
special group. That family is stable under the row-span/coordinate
actions, and it suffices to prove detection by this family. Every witness
is then a witness in the full actual family. The openness of detection
and the Borel fixed-point reduction have the stated quantifier order.

## 2. Completeness of the plane types

Under the two caps, gamma<a-2=2rho+1 and gamma<2delta+1. I checked the
lower-ideal size exclusions against the sector table, including W0 in
the star-reserved sectors for epsilon=4. A long-special cell must lie
at the first first-coordinate level and least opposite reserved cell.
Two long axes, a cross-special cell, or an outside-W cell away from the
base reserved cell would require more than gamma cells.

Thus the list consists of inside-W ideals (with the stated possible
long-special corrections) and the first-direction stripes. For the
latter, the whole W base column is mandatory, and when epsilon=4 so is
the first extra W0/W direction. Inside-W and outside-W cases remain
distinct at d=gamma-delta equal to zero or minus one.

## 3. Large-projection and small-projection coverage

For j>=rho-1 the count
`ell<=gamma-j+1<=gamma-rho+2` is exactly the input of the sharpened
relation theorem. The two special correction coefficients, interpolation
remainder and same-factor source constraints remain in that theorem.
Its first covectors fit in the main reserve even when gamma itself
exceeds the common reserve. No assumption gamma<=delta is reintroduced.

For j<=rho-2, the actual safe Ferrers response gives distinct long-cell
exponents at least L+2, with a common least exponent in every first row.
Every cell of one first index uses the same vector alpha_i. Reserved
long covectors make the mixed correction terms vanish literally.
These are exactly the hypotheses of the local and allocation theorems.

I checked every integer remainder case:

* Epsilon zero, d<=0: the {1,3,5} capacity decomposition has the correct
  parity, B<=gamma<=5B, and reserve at least gamma.
* Epsilon four, d<=-2: the main (a-4)-node reserve is delta-2>=gamma;
  the perfect four-block receives no residual input.
* Epsilon four, d=0 or -1: the eight/nine or eight/seven/nine sums give
  exactly a first coordinates, gamma outputs, delta reserve dimensions
  and k marks. The full local eight-block theorem covers all patterns.
* Positive d: the numbers B-d, d-epsilon/4, and epsilon/4 of nine,
  eleven and ten blocks are nonnegative. Their sums are a, gamma,
  delta and k exactly. The second cap is precisely d<=B.

The positive-deficit local theorems have only the monochromatic full-bin
exception. The ordered-allocation proof removes that exception for all
rows with ell<=delta=gamma-d. Its corrected singleton branch uses one
additional front cell after emptying singleton rows, so it never asks
for two cells in a one-place remainder. The fixed row/block multidegrees
and lexicographic block scales isolate one nonzero determinant term;
an arbitrary feasible allocation alone is not being used. Independent
global first covectors and positive, distinct node scales can be imposed
on the same nonempty open.

## 4. Outside-W stripes and common tuple compatibility

The first-stripe theorem has the same two size exclusions and the same
block-count cap. Its W or W0 base-column injection, one-dimensional
eleven-block quotient outputs, repeated-index scaling and completion by
outside-W directions handle all additional reserved cells. In epsilon
four the coupled ten-block supplies the mandatory W0/W direction; it
is not replaced by a zero-output perfect four-block.

The raw block patterns all have the required H0,H1 flag and exact point
count. Transport acts on the actual mixed tangent space, including the
extended long factors, by the identity in Section 2 of the integration
paper. Hence the separately constructed witnesses detect the different
fixed planes at the same permitted paired tuple. The closed invariant
bad locus is therefore empty.

## 5. Exact endpoint and unrestricted conclusion

Substituting gamma=4k-3a gives the first endpoint
`k<=floor((41a-116)/45)`. Integrality of u gives
`epsilon=4(k mod 2)`. The second cap is then

    11k+(k mod 2)<=10a.

For odd k, 11k is odd and 10a is even; thus `11k<=10a` already implies
`11k+1<=10a`. For even k the additional term is zero. This proves the
exact second endpoint `k<=floor(10a/11)` and hence the stated minimum.
Every positive admissible gamma below it is included, without omitting
a parity subclass. The three-fifths cap satisfies both inequalities for
a>=257.

The conclusion is `for every plane there exists an actual head` on a
suitable core tuple, followed by unrestricted openness and the inherited
exact-budget stacking interface. Since k<a and h=(a+1)/2, the expected
core-rank open can be imposed simultaneously. The tail arithmetic and
integer-grid factors are separate consequences with the same actual
three-arm interface; finite controls do not replace this geometric proof.
