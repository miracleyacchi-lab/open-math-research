# Independent review of the cap-20 exact critical tail

2026-12-08 JST. Reviewed source:
`../EXACT_SHARP_TAIL.md`, SHA256
`7ac2b714a11e9aa347daac891bd2edc9f4ca1efc1c24ae46b2c6ab771baeecf9`.
Reviewer: the relation-incidence agent, independent of the tail author.

**Result: PASS.** This review concerns the deduction from the established
full cap-20 detector and the inherited exact-budget stacking theorem.
It does not substitute a partial stronger detector, and it does not
assert geometric Lean verification or a solution below the remaining
tail threshold.

## Exact count, residue and parity

I checked the identities for r=ceil(am^2/(a+2m-2)),
q=(m-h_nu)/2, k=r-aq and gamma=4k-nu*a:

    gamma*(a+2m-2)=a(a-2)^2+4sigma,
    q*gamma-Z_nu(gamma)=sigma,
    0<=sigma<a+2m-2.

The first identity places gamma in the interval
`[C/D,C/D+4)`, so gamma is exactly the smallest integer in the required
residue class above C/D. This proves the endpoint-inclusive condition
`0<gamma<=g` if and only if `m>=M_nu(g)` at the relevant parity.
The two h_nu parities are opposite. Taking their maximum threshold
therefore covers every integer width above that maximum.

The nu3 cap is exactly

    G3=4 floor((8a-5)/9)-3a,

because substituting gamma=4k-3a in 9gamma<=5a-20 yields
`k<=floor((8a-5)/9)`. The new cap exceeds the frozen cap-128 value by
exactly twelve, for every a. It is positive for a>=257.

## Stacking and original tangent quantifiers

The proved cap gives k<a, and the stated expected-core-rank inequality
has the required dimensions. In particular

    Z3(gamma)>a((s+1)^2-2a+1)=a(s^2-2s)>gamma.

The smaller final remainder may be extended to a gamma-plane in the
original core conormal; universal detection of that plane detects its
subspace. The slack identity supplies q*gamma>=Z, and the inherited
cross-head opens give the original three-arm spanning conclusion with
exactly aq+k=r points. No point removal or count rounding is hidden.

For N=am^2 a nonzero original N-square tangent minor is a polynomial
of degree at most 2N in each individual actual factor coordinate. A
Cartesian grid with 2N+1 values per coordinate therefore contains a
nonzero evaluation. The resulting x,y,z arrays are fixed before the
universal quantifier over the target T. The conclusion is tangent
spanning with all three arms, not a bound on the maximum tensor rank.

## Independent arithmetic checks

I independently recomputed the division

    9a(a-2)^2/(10a-112)-(a-2)/2
      =9a^2/10+299a/50+9647/125+533232/(125(5a-56)).

At a=257 the constant and rounding contribution is exactly
`2539329/30725<83`; it decreases thereafter. Combining with the retained
nu1 bound proves the displayed sufficient both-parity threshold. I
independently recomputed all six table rows, including both exact
parity starts, the frozen comparison and the explicit ceiling, and
obtained the recorded integers.

These arithmetic calculations verify the formulas and transcription.
The general tail deduction uses the exact identities, the full
cap-20 input and the inherited openness/stacking theorem. All earlier
coverage remains available as a union or minimum where appropriate.
