# Projective/HIGHER: actual fixed-fibre rank guards

The paper's selected support arc and the contact flags must use the
same physical state. MovingFlag110 previously needed three separate
ArcRankOpen premises for the literal coefficient map, its fixed
quotient stack, and every marked stack. This module proves these
opens from one denominator-cleared polynomial chart for the varying
coefficient map, with the right-space divisors and stack dimensions
held fixed. The only extra block entries are constant actual
projections multiplied by that same denominator.

At the base point a splitting onto the actual range produces fixed
compression matrices P,Q with P A(0) Q=1. The determinant
det(P A(T) Q) is then a polynomial nonzero at zero, and its
nonvanishing implies that rank has not dropped. The upper rank bound
at the selected point ensures rank cannot rise. This yields the
three rank opens in terms of one actual arc, with no arbitrary
separate chart samples or assumptions that independently moving
kernel bases were valid. The fixed bases can depend on the base
point; they do not vary with T.

Remaining for the H3 branch: construct the physical fraction arcs
for every requested support velocity with faithful chart coordinates,
and verify the common maximal-rank bounds, support containment and
the contact-fibre dimension comparison on those actual arcs. The
main wrapper explicitly keeps these assumptions. It does not claim
unconditional PROJECTIVE, HIGHER, or GridSpan. No GitHub or official
checker invocation was performed.
