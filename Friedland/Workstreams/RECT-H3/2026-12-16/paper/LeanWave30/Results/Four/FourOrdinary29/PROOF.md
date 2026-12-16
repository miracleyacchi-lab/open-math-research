# FOUR: the entire ordinary odd branch

Let R=expected 4 b c. For every Strict 4 b c, the theorem
RectangularH3.Four.Bins.Shape.Opposite.Asym.outside_paired proves
GridSpan 4 b c R unless the exact arithmetic predicate Paired of
OddParams29 holds. No approximation or dimension threshold is used.

## One coordinate less

Flex b k l m D J permits k+D≤b+1 rather than the old equality b=k+D.
Assume 0<l≤m=b+D, k≤b and m<kl≤(D+2)m. Put
J=floor((kl−1)/m)−1 so (J+1)m<kl≤(J+2)m. For j=0,...,J the
padded incident widths are floor((j+1)m/l)−floor(jm/l)+1.
The last width is k−floor((J+1)m/l). Use the last and penultimate
bins for direct arms. Retain the full width for every earlier bin,
followed by an omitted marker. Take the first derivative block to
be one of the widest. The initial space has dimension

    e = b−floor(Jm/l)−J ≥ width(J+1) ≥ 1.

Here the regular width at J is at least two. Thus the last direct
polynomial fits initially. The penultimate fits before the first
marker because regular widths differ by at most one. This projection
is not used for derivative rows and can therefore also use the first
derivative block. If J=0, k≤b suffices directly.

Take the pulse exponent one greater than the widest derivative block.
The maximal first width makes every initial coefficient silent in all
derivative rows. The previous marker keeps every other earlier block
silent even when one step narrower. The reversed Vandermonde identities
from DualMoments28 give the desired polynomial of each derivative bin
times a known power of its nonzero node. Introduce one nonzero scalar
on all derivative coefficients and use the verified injective pencil
specialization to recover the joint direct and derivative system.
No separate independence of those rows is assumed.

## Applying the two directions

For odd R=2m+1, write D=m−b, k=b−D−1, l=c−m−1. The short branch uses
G59.short_four, and c=b+3 uses the existing OneSided.a4_first_gap.
Otherwise c≥b+4 and the ceiling gives D>0, k,l≥D+2 and l≤m. Suppose
kl≤(D+2)m. This implies l≤3D+3 by k≥D+2, so

    (k+1)(l+1) ≤ (D+3)(m+1).

The Flex construction applies both to (k,l,m,D) and to
(k+1,l+1,m+1,D+1) with the same b. The projection realization uses
arbitrary prescribed distinct opposing slopes; arbitrary equal-cardinality
middle spaces are transported to Fin b. The independent middle/third
intersection and perturbation in UnequalGluing29 then prove actual
GridSpan 4 b c (2m+1). The even branch imports AllFourEven29 unchanged.

## What remains

If kl>(D+2)m, put δ=kl−(D+2)m. Then 0<δ≤D, k,l≥D+3, l<m,
2δ+l≤3D+3 and (k+1)(l+1)+δ≤(D+3)(m+1).
The predicate Paired contains these conclusions and the defining
equations. The theorem four_iff_paired is an exact equivalence between
all strict first-axis-four targets and the restriction to Paired.
This does not assert that every Paired case is unknown by every route,
nor that the paired construction has been formalized.

For example the strict format b=10, c=20 gives R=ceil(800/32)=25,
D=2, m=12, k=l=7 and δ=1, with 2δ+l=9=3D+3 and
(k+1)(l+1)+δ=65=(D+3)(m+1). Thus the arithmetic restriction is
nonempty. This is a hand calculation, not a new Lean GridSpan proof.
