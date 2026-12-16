# Rectangular H3 Lean continuation — Wave 12

This is a checked partial formalization, not a proof of H3Exact.

**Genuine coupled slices.** MatchingSliceGlue proves sliced matching
case 2 as an actual bounded integer-grid proof. Each receiver uses its
own marked tangent columns, a whole neighboring rectangle, and genuine
outside radial labels. An off-diagonal entry of the rectangle is
obtained by subtracting two actual tangent arms and dividing by their
common nonzero parameter and distinct slopes. Diagonal entries are
actual radial columns. Receiver chart witnesses live on one raw factor
coordinate space; the common nonempty open and one common perturbation
are checked. This is not a formalization of paper case 3.

**Coverage.** The constant-time integer gate considers whether
a*b ≤ r+t*(a+b−2) with t=min(floor(a/2),floor(b/2),floor(r/c));
any choice of slicing axis is permitted. All strict formats whose
deficit is a multiple of L=a+b−2 are proved with no extra assumption.
The strict short-axis layer one below a multiple and the general
rounding margin are also proved. A two-parameter family is proved
on the long side with r divisible by neither a nor b; it has arbitrary
first-axis size. The perfect-budget lemma explains a necessary
divisibility condition of this construction only.

**Short third axis.** First axis 7 is unconditionally checked outside
the following two tails: (odd b≥39, c=b+1) and (even b≥70, c=b+2).
Three new GF(2) seeds are checked and four seeds use the symbolic
coupled-slice theorem. Only the actual seed grids (7,39,40;130) and
(7,70,72;240) are needed to cover those tails by the verified lift.
Their separate external GF(3) numerical verification is not a Lean
GridSpan proof.

**Near and long remaining geometry.** Three exact a=4 first-gap
certificates extend the checked small widths. The no-exterior
two-owner common-slot step and variable-size filled/plain receiver
construction are checked under their stated local hypotheses. No
arbitrary near-diagonal or nondivisible long coverage follows solely
from the local tests. General missing graph-wide assignments remain
to be formalized at the actual dimensions.

See REPLAY for build ordering. Earlier verified waves and archive
receipts stay unchanged; new sources and drafts are kept separately.

The first-gap a=4 finite range is checked for 10≤b≤12. The all-width
first-gap paper route and its local Cauchy/annihilator lemmas are
archived separately from the verified fixed cases.

In the two larger a=7 perfect cases the standalone GF(3) artifacts
include all exact matrix inverses and independent integer replay.
The generic GF(3) soundness, the first seed's literal radial subsystem
and two typed donor-block inverses are checked. The full grids remain
open as Lean obligations. The donor-block inverse alone does not
certify linkage to the tangent rows of the first seed.

An additional unbounded local mark test proves a nonempty polynomial
open for one genuine marked-row matrix. Its three-mark and second-plane
joint assembly is still a separate obligation.
