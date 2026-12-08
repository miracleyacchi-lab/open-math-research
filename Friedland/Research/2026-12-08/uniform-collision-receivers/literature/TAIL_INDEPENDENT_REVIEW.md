# Independent review of the improved both-parity tail

2026-12-08 JST. **PASS as an exact arithmetic corollary of the full
paper-level detector inputs.** No geometric Lean verification is asserted.

| Reviewed source | SHA-256 |
|---|---|
| `../IMPROVED_BOTH_PARITY_TAIL.md` | `a1438ff4db90057d86a18a6f7bef467bf1845b9374e3a04bbd98c132e747a060` |
| `../nu1/FULL_NU1_FIVE_SEVENTHS_CAP.md` | `478d85bc5c96ec289a903b361ae0abae92daad1103430ffe76cb033daff396de` |
| `../../beyond-common-reserve/FULL_UNIVERSAL_DETECTOR.md` | `69f7dad69db5122a9c5d9836beee0f84a4d8daf27b725d26aed32c19a22a5105` |

The nu1 input was independently reviewed in `NU1_INDEPENDENT_REVIEW.md`.
The frozen nu3 input has the earlier independent full-theorem reviews.
This review checks their composition, not a replacement of their
geometric hypotheses by endpoint counts alone.

## 1. Endpoints and exact critical counts

For nu1, `7gamma<=5a` and `gamma=4k-a` give exactly
`k<=floor(3a/7)`. For nu3, the first cap gives
`k<=floor((41a-116)/45)`. The second becomes
`11k+(k mod 2)<=10a`; its nonnegative slack has the same parity as k,
so it is exactly equivalent to `11k<=10a`. Thus the two displayed
endpoints are correct, positive for odd `a>=257`, and include every
smaller positive admissible remainder.

I independently expanded the critical count at
`q=(m-h_nu)/2`, `k=R_a(m)-aq`. The identities

\[
\gamma(a+2m-2)=a(a-2)^2+4\sigma,
\qquad q\gamma-Z_\nu(\gamma)=\sigma
\]

hold exactly, with `0<=sigma<a+2m-2`. Therefore gamma is the least
integer in its prescribed residue class above `C/(a+2m-2)`. The
endpoint test `gamma<=g` is precisely `g(a+2m-2)>=C`, and the least
width of its parity satisfying it is the stated `M_nu(g)`.
In particular the argument retains every ceiling carry and the exact
point count `aq+k=R_a(m)`.

The full detector inputs include all dimensions at most gamma and the
unrestricted openness/stacking statements. Hence
`q gamma>=Z_nu(gamma)` is sufficient here: each required residual
subspace has an actual admissible head, and the common-factor opens
are those already proved in the full input. No unproved independent
mixed-image assumption is inserted at this step.

## 2. The subtraction of one and the sufficient polynomial bounds

The endpoint estimates give
`G1_new-G3 >= (6a-264)/77 > 2` for `a>=257`. The residues differ by
two modulo four, so `G3+2` is a permissible nu1 remainder. The exact
Theta gap `C/(G3(G3+2))` exceeds two, since `0<G3<a` and `a>6`.
As each parity ceiling lies in its half-open interval
`[Theta,Theta+2)`, this proves
`M1(G1_new)<M3(G3)`. The nu1 parity already covers the preceding
integer. The nu3 parity does not cover `M3(G3)-2` by its endpoint
test. Therefore `T7=M3(G3)-1` is precisely the least contiguous start
provided by these two full cap intervals. This statement correctly
allows other older methods to cover additional widths below it.

I independently recomputed the two rational differences `Q-F1` and
`Q-F2`, their polynomial numerators, and the displayed division of F2.
They agree exactly with the text. The shift `a=b+257` makes both
numerators positive for `b>=0`. The floor-loss bounds used before
these rational comparisons rely on integer a; the final text correctly
states the resulting conclusion for **odd integer** `a>=257`.

For `a>=1277` odd, the second nu3 floor controls. The constant and
remainder in F2 sum to at most 14 for `a>=392`, because
`148720/(7a-40)<=55` there. Since the exact contiguous threshold is
`M3-1`, the stated sharper constant 13 is justified. Both uniform
polynomial bounds and the leading coefficient `11/14` follow.

## 3. Tables, retained coverage and quantifiers

Using a separate short integer computation, I recomputed all nine table
rows, including the earlier starts using the old nu1 endpoint and the
same sharp nu3 endpoint. Every entry agrees. At a=265 and a=275, the
one-unit change is exactly parity interleaving, as stated. The explicit
instruction to retain the union with older bands and isolated results
prevents an accidental loss of previous coverage.

A nonzero maximal minor of the original three-arm tangent matrix has
coordinate degree at most `2N`, where `N=am^2`. The product-grid
univariate root argument consequently gives factor coordinates in
`{0,...,2N}`. These arrays are fixed first, and their surjective linear
tangent map then represents every target tensor using the three sets
of variation coefficients. Equation (14) has exactly this quantifier
order and retains every arm. It is not a claim that every target has
CP rank `R_a(m)`; dominance and the separate dimension bound give the
generic-rank equality.

No mathematical gap was found in the final snapshot. The result is a
both-parity sufficient tail for odd `a>=257`, with leading coefficient
`11/14`, and leaves the stated unbounded small-width region open.
