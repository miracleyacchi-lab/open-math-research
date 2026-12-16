# Crossed two-plane construction, arbitrary parity and remainder

For b≥4, c≥b+4 and expected rank b+c−2 we prove
`GridSpan 4 b c (expected 4 b c)`. Equivalently (c−b)(c−b−1)<2b+6.
This removes all parity and Euclidean-remainder conditions **within this
band**. It does not cover rank strictly less than b+c−2.

## 1. Fit two independent local charts

Write c=b+(m+d)+2, with m,d positive and |m−d|≤1. Give the source
plane b+m labels and the opposite plane b+d labels. The source therefore
has m+2 marked quotient coordinates modulo the opposite third span.
Write b=(m+2)n+t, 0≤t≤m+1. The construction below uses m≤2n.
For the exchanged argument the quotient, n and t are computed afresh.

In one direction the opposite ordinary rows can be any permutation
matrix. After undoing this permutation the opposite radial equations are
exactly SymRadial28. They set f_p=−λ_p h_p with λ injective, and recover
one entry of h per colour from the remaining entries. Given any t'≤d
prescribed coordinates, select a section of the surjective opposite
colour map and use a permutation sending t' distinct section entries to
these coordinates. Thus it is enough for the source chart to kill h
off these prescribed coordinates, for every injective λ. This is a
witness for an open condition, not a constraint on final parameters
(PairPivot28).

The source has (m+2)n old labels and t tail labels. Split the old labels
into the old n-receiver buckets and attach their standard colour map.
At a chosen bucket the old local Cauchy chart kills the projected h
on all old coordinates.

* If t≤d the tail can be left entirely to opposite radial equations.
  Pad the old parameters by zero rows and columns (PairLocal28).
* Otherwise t=d+e, e=1 or 2 since m≤d+1. Reserve the first d tail
  coordinates. Assign to the two ordinary buckets two distinct physical
  tail labels, and to every dependent bucket its own negative label.
  This is possible since t≥2. Also give every source colour a distinct
  tail sender of that colour; t≥m. These two assignments need not be
  disjoint. At each chosen bucket specialize just one tail sender, the
  physical sender in an ordinary bucket or its colour sender in a
  dependent bucket. Its row is 1 on each of the last e coordinates,
  zero elsewhere. The sender has zero voice. The old direct and divided
  differences restrict exactly as before, because the negative-label
  voice and every receiver voice are zero too (PairOverlay28).
  After the old coordinates vanish, the selected direct marks read the
  sums of h and of f on the last e entries, with a minus sign in the
  dependent case. These two sums kill one or two entries: in the second
  case use the distinct λ values (PairLocal28, PairHit28).

Each template is transported to the same Fin b. The masked rows and
divided differences commute with the relabelling, including the
dependent labels. The opposite colour map is surjective regardless
of its tail choices by the ordinary cyclic pattern. Consequently the
two templates impose **no compatibility condition on their divisions**
(PairRoute28, PairReady28).

## 2. From local witnesses to actual tangent spanning

PairTests28 forms the polynomial matrix of opposite radial rows and,
for every active (colour,label) at the chosen bucket, two direct tests
and one divided difference. It proves equivalence with kernel triviality
and intersects the opens for all buckets of both planes and both middle
spans, in one pair of parameter sets. No sum of independent local ranks
is used. PairFrame28 identifies the two common spaces of size b−2 and
places all quotient slots on separate coordinate axes. The resulting
third dimension is (m+2)+(d+2)+(b−2)=c.

PairGone28 uses the genuine opposite pivot plus every tagged test to
eliminate the opposite plane at zero parameter. PairFamily28 handles
the two different label types in the same augmented pencil: one common
nonzero parameter suffices, and each extra row is a consequence of
the actual arm equations at this parameter. PairGrid28 assembles the
two directions and the pre-existing integer-grid transport. The label
count is (b+m)+(b+d)=2b+m+d.

## 3. Arithmetic

Put M=c−b−2. The rank test from A4ManyRank is M(M+4)<2b+M+4.
For m+d=M with m,d positive, failure of m≤2n implies
2b≤(m+2)(m−1)+2(m+1)=m²+3m. But M≥m+1 gives
M(M+3)≥m²+5m+4, contradicting M(M+3)<2b+4.
The exchanged inequality follows as well. Choose m=floor(M/2) and
d=M−m. This proves the entire claimed band without any finite check.
