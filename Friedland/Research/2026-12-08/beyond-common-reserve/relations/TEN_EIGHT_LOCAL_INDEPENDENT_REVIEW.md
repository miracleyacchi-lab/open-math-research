# Independent review of the coupled ten- and eight-slice local theorems

2026-12-08 JST. Reviewer: the relation-incidence / eleven-slice agent,
independent of the two local-theorem authors. This is a review of
characteristic-zero paper proofs. It does not assert Lean verification.

## Exact reviewed versions

| Source | SHA256 |
|---|---|
| `../controls/TEN_LOCAL_COLUMN_THEOREM.md` | `da6165f087eb7478104a4762f6256f511ddd3cb909bfe673d5eaa2b0984288b0` |
| `EIGHT_LOCAL_COLUMN_THEOREM.md` | `cbb310a2714ce9ccb3952f13c9aba3438a3460d8c57925e05d05bbf66af73a69` |

**Result: PASS for the stated local all-exponent theorems.** The ten-slice
block detects every pattern of at most six distinct cells except six
equal exponents; the eight-slice block detects every pattern of at most
four distinct cells. Exponents are integers at least four, and every
first index uses one shared vector throughout its cells. Their use in a
global detector additionally requires the actual no-overflow monomial
range, exact block counts and common mixed-tuple transport.

## 1. Actual homogeneous spaces and monomial maps

I checked the mixed marks, the spans H0 and H1, and their common
annihilator W. In both blocks the two extra E equations on the disjoint
chain kernels have determinant `t_6^r-t_1^r`, nonzero for every nonzero
integer r. Thus p1=q1=0 is a consequence of the actual E equations.
The displayed four remaining radial columns are consequently the actual
homogeneous image, with independent two-column images on each chain.

On the five-chain I independently recomputed, with x=2^(-n),

    det(H5 D^(-n) C5)
      =62 x^4 (x-2)(x-1)(2x-1)(8x-1).

This is the reciprocal-variable form of the ten-slice formula. The
possible integral zeros of the first chain sum are n=0,-1, and the
geometric ratio between its two column sequences is 32. The reviewed
eight-slice version contains those corrected values.

For the eight-slice three-chain, subtracting its two sums gives exactly

    (T^(3-2n)/2) x(17-31x),  T=64,

which is nonzero for n>=4. Hence the asserted map W4 -> V4 is an
isomorphism for every permitted n. For ten slices, the two invertible
five-chain blocks imply injection W5 -> V6; the images are hyperplanes.
The full transversality `W intersect D^r W=0` shows that these
hyperplanes are different for distinct exponents, as claimed.

## 2. Shared-vector multiplicity patterns

Every displayed support vector satisfies all equations defining its
stated W. Where coordinate-support injection is used, the complement
contains the required two independent rows of the five-chain image.
I independently verified the complementary minors -3052 and 2046, and
the annihilator

    (38,31,17,0,0) C5 = 0.

The generalized Vandermonde arguments therefore apply to arbitrary
distinct exponents within each repeated group; exponents belonging to
different first indices are allowed to coincide.

For the ten-slice 4+2 pattern and the eight-slice fourfold pattern, a
dependence gives P(2)=P(8)=P(16)=0 and
`31P(128)=38P(64)`. A singular real matrix has a nonzero real kernel,
so it is valid to use the real polynomial P even though the desired
independence is over C. Dividing by its least power leaves a polynomial
whose derivative has at most three terms, hence at most two positive
zeros. The three prescribed roots force those derivative zeros below
16. Its absolute value strictly increases above 16, so

    P(128)/P(64)>2^n_min>=16>38/31.

Fewer than four nonzero terms already contradict the three roots. This
proves the claimed arbitrary-exponent exclusion without sampling.

For ten slices 2+2+2 and eight slices 2+2, quotienting by the first
pair spans leaves the two coordinates

    f(n)(-1,32^n),  f(n)=2^n(31*2^n-38)>0.

Distinct exponents give an ordinary two-by-two Vandermonde determinant.
This checks the remaining patterns with shared first factors.

The ten-slice singleton completion uses finitely many nonempty opens in
an irreducible product of W spaces. A repeated group has two distinct
exponents, so its span can avoid containment in each prescribed
singleton hyperplane. Every resulting quotient map is onto. The
all-singleton case and the unique all-equal exception follow from the
five-dimensional hyperplanes. The eleven partitions of six and the
five partitions of four are covered. Enlarging smaller families by
new first indices preserves the conclusions by restriction.

## 3. Global scope

The eight-slice boundary constructions at d=0,-1 have the stated
dimensions, mixed counts and reserve dimensions. Their component local
theorems allow every allocated pattern, so the ordinary hierarchical
scaling argument suffices there. Positive-deficit ten- and eleven-slice
blocks require the nonmonochromatic allocation supplied separately by
`GLOBAL_ORDERED_ALLOCATION.md`. No independent response matrix is
substituted for an actual factor family in either local theorem.

The exact symbolic computations above are transcription checks. The
all-exponent conclusions rest on the factorization, Rolle argument,
Vandermonde determinants and irreducible-open arguments in the proofs.
