# Independent audit of the sharpened actual relation proof

2026-12-08 JST. Reviewer: independent mathematics/literature agent.

**Result: PASS, as a characteristic-zero paper proof with its stated
inherited geometric inputs.** This is not a Lean check of the geometry
and does not close the assigned Friedland conjecture. The reviewed file
is `SHARP_RELATION_STRATA.md`, SHA-256
`e63b7ebc3c9acf63c2add0749db58487f6e55ede29ac353570b79eee1ba943e5`.

The review covers the complete file, including its full universal
corollary `9gamma<=5a-20`; it does not promote the stronger, restricted
large-projection theorem to a universal result.

## 1. Saturation of the polynomial evaluation bound

For `V=P1 tensor A direct_sum span(1,t^2) tensor B`, evaluation at two
generic x,y with x!=y and x!=-y is an isomorphism on V. If S has
dimension 2q and generic evaluation rank q, its map to E(x) direct_sum
E(y) is therefore an isomorphism. Prescribing (v,0) gives the exact
interpolation vector

    ((z-y)/(x-y)) (v_A, ((z+y)/(x+y))v_B).

At generic z its image has dimension q, so the inclusion in E(z) is
equality. Comparing with interpolation of (0,w) at two different z
forces E(x) to be invariant under a nontrivial relative scaling of A
and B. Its two spectral projections split it as A0 direct_sum B0.
Polynomiality and equality of the dimensions then give precisely
`S=P1 A0 direct_sum span(1,t^2) B0`. The proof includes arbitrary
finite-dimensional A,B and does not extrapolate from an example.

## 2. Actual saturated relations and radial exceptions

For an A-relation the two values f,Df lie in U. The condition
`U intersect DU=0` forces f=0. For a B-relation, q lies in U and
`D^2q+b lambda` lies in U. The condition `b notin U+D^2U` first forces
lambda=0; then `U intersect D^2U=0` forces q=0. Thus removing the
spurious 2q ell free right-side parameters is justified on the actual
stripe equations, including their mixed source corrections.

The split-space parameter dimensions are 1,2,1 for q=1,2,3. For the
radial row `(1,t^L,-t^3,-t^2)`, the two B coordinates have ratio t.
Consequently the exceptional-node bounds are respectively 0,1,2:
the only remaining q=3 A-line condition `t^L=c` implies
`t(1-t)=c^2` on the sparse roots, a nonzero quadratic equation. This
independently verifies the affine bounds

    2n+gamma+1, n+gamma+3, gamma+3.

No exceptional-node Grassmannian freedom or actual lambda is omitted.

## 3. The unique contained five-relation stratum

The rational normal calculation correctly reduces the q=3, k0=5
contained case to `(t^2,0,0,1)`. If the normal's third coordinate were
nonzero, division by it would give the three independent functions
1,t^2,t^3 in an image of dimension at most three. Requiring v,t^2v
in their span makes v constant, while t^4+t^3v gives a contradiction.
Thus the unique S* and its actual relation equations follow.

Transversality kills p1,q0,lambda0. The remaining variables are q1,
one element of U and at most z lambdas. The injectivity of the actual
reserved response recovers its source from the radial equation. This
gives n+ell+z, without assuming the source itself vanishes.

## 4. Rank-one quotient lines, including singular pencils

For an A-pair the possible quotient line has a lift v satisfying
`(D-dI)v in U+DU`; the right side has dimension 2ell. For generic d,
the projective solution fiber has dimension 2ell-1 and d adds one
parameter. At the finitely many singular d, simple spectrum adds at
most one kernel dimension, giving a projective fiber of dimension at
most 2ell. Quotienting by U cannot increase dimension. The c=0 case
is contained in the smaller projective image of DU.

For a B-pair, replace D by D^2 and the right side by
`U+D^2U+C b`, of dimension at most 2ell+1. The sparse roots have
distinct squares, so the same singular-pencil count applies. This
gives line-family dimension at most 2ell+1, including lambda-only
and c=0 possibilities.

For a fixed quotient line, each A-pair is determined injectively by
two scalar coefficients. The same is true of each (q,lambda) B-pair
by the exact transversality and b condition. Four pairs therefore
contribute at most eight affine dimensions. The actual reserved source
is unique. The total affine bound is 2ell+9; projectivizing the whole
candidate subtracts one, while leaving its quotient line unchanged.
Thus the claimed projective 2ell+8 does not subtract a scale twice.

## 5. Remaining strata, arithmetic and genericity

Each table entry was checked against the appropriate frozen independent
and contained bounds. In particular k0=2 requires
`n>=2ell+29`; k0=4 requires both `n>=4ell+34` and
`gamma>=4ell+20`. On substituting

    ell <= gamma-a/2+7/2,
    gamma <= (29a-464)/45, epsilon<=4,

the three margins are at least `(32a-872)/45`, `(19a-484)/45`, and
`(a-46)/15`, all positive for a>=257. The other comparisons are weaker.

The eight-times-incidence margins in the reviewed file independently
simplify, at that worst upper cap and epsilon=4, to lower bounds

    (144a-4824)/45,
    (32a+208)/45,
    (72a-4392)/45,
    (64a+56)/45,
    0, (80a+160)/45,
    (96a+624)/45, (16a+5504)/45,
    (60a+660)/45.

Thus every nonzero rank stratum has affine dimension at most the
number of generic row constraints; projectivization gives the strict
incidence inequality. The full-rank stratum has affine dimension
exactly 3n+gamma=8u, and the zero-rank stratum is killed directly by
the same transversality and source injectivity.

The input construction remains valid: the response-deletion margin
is at least `(19a+551)/180`, the degree witness has
`5a-6gamma-2epsilon-19>0`, and `n-u>=ell`. This confirms that the
generic X may have full row rank while annihilating the selected ell
first covectors. It does not require gamma independent first vectors
in the reserve for the restricted large-projection theorem.

## 6. Full corollary and exact epsilon orbit

Under `9gamma<=5a-20`, the larger-projection hypothesis follows from
`45gamma<=25a-100<=29a-464` for a>=257. For the remaining small
projections, `B=(n-gamma)/4` is an integer and the exact inequalities
`B<=gamma<=5B`, `gamma=B (mod 2)` give B paired 5/7/9 blocks. Only
the single prescribed four-slice block is added when epsilon=4.

The stronger inequality `n-u>=gamma` holds even at the epsilon=4
endpoint, since `5n-9gamma>=0`. All selected first covectors can
therefore avoid the perfect padding. Its actual source is zero and
no residual capacity is assigned to it. The combined marks have
exactly the original paired-plus-three-mark orbit and point count.

Finally `delta-gamma>=(20-epsilon)/8>=2`, so the original fixed-plane
confinement to W still applies. The long-special classification also
applies because gamma<2rho+1. The bad-locus argument, inherited
unrestricted-core openness and exact-budget stacking therefore have
the required hypotheses. This proves the complete cap-20 corollary.

The reviewer did not find a gap in this result. Beyond its stated cap,
new first-direction stripes and the general inside-W small-projection
receiver must still be treated separately; the reviewed file explicitly
retains those obligations.
