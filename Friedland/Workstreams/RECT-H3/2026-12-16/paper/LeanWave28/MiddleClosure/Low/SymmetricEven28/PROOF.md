# Symmetric two-plane construction: the critical even gap

Notation in these modules: **m counts extra labels per plane**. Thus
c=b+2m+2, r=2b+2m; the parameter called m in the one-sided chart is 2m
here. Let b=(m+2)n+t, 0≤t≤m, m>0 and m≤2n. We construct a genuine
grid witness at rank r. At b≥4, r is critical iff
(2m)(2m+4)<2b+2m+4; this inequality implies the size bound m≤2n.
The omitted remainder t=m+1 has its own extra-mark construction, not
part of this packet.

## Planes and radial coordinates

Use b ordinary labels P and m extra labels, once on each of two planes.
The ordinary middle rows Y_p have arbitrary coordinates; extra row d
is the negative sum of the rows of colour d. Slopes s are injective on
Option P, so all extra labels share the same slope s(none), distinct
from ordinary slopes. The usual conormal pivot is applied separately
on each plane. Each third family spans a common (b−2)-space and its
own m+2 quotient slots: a representative for each slot is a unit vector,
every other label adds its own common coordinate. This is checked by
explicit span inclusions (SymFrame28), not a general-position argument.

At one quotient slot of one source plane take two target contractions
f,h. The target's genuine third-arm equations give
Y_j f + s_j Y_j h = 0. With ordinary target rows the identity, f_p =
−s_p h_p and the additional radial row of each colour recovers one
reserved h-coordinate, since its slope differs. Select all t tail
labels as reserved and select one suitable old label for every unused
colour (SymRadial28, SymShare28).

## Local tests and simultaneous choice

There are m+2 buckets of n old labels. At the selected bucket use
the previously checked receiver chart on these ordinary coordinates.
Pad its middle rows with zero columns, vanish also on the reserved
ordinary columns, and give tail rows zero voice and zero middle row.
The masked direct equations on h, on f, and the masked divided
differences on h restrict to exactly the old receiver equations on
the projected h (SymEmbed28, SymTest28). They kill every nonreserved
entry. The radial rows then kill all remaining entries of h and f.
The local witness only proves a nonempty open at one bucket in one
direction. The full joint coefficient matrix is polynomial in the two
planes' independent rows and voices, with fixed slopes. SymOpen28 proves
the equivalence with injectivity, and SymShare28 intersects these opens
for all buckets in both directions, together with both middle spanning
opens. No simultaneous identity or sparse choice is assumed.

## Why the divided differences are actual

Give the first-factor families on planes spanned by a,b and c,d the
respective shapes a+s_j b+v_j(z d), c+s_j d+w_j(z b), with common
parameter z and voices v,w. For each colour restrict the honest
annihilator to its mask. The middle rows sum to zero; the already
proved velocity identity with coefficient one on every row gives
the divided-difference equation times z. Only when z≠0 do we cancel
this scalar (SymTrans28).

We impose these additional linear equations also at z=0 in an **augmented**
system. At zero the planar pivots kill the target contractions throughout
the target third span. The quotient tests just proved then kill them on
the opposite slots; these span with the target space, in both directions
(SymZero28). Thus the augmented system is injective at zero.

The augmented system is an affine pencil L+zM on conormal probes
(SymEquations28). The space of probes embeds injectively in finite basis
coordinates. A left inverse of L and a left inverse of this embedding
reduce injectivity at some z≠0 to that of a finite I+zD, invertible at
zero (SymPencil28). At this nonzero z the augmented equations already
follow from the genuine three arms, so the genuine conormal kernel is
zero. SymFamily28 invokes the checked integer-grid transport with exactly
2(b+m) labels; SymGrid28 supplies the actual frame, common parameters
and arithmetic. There is no passage from local rank counts to global
rank by addition.
