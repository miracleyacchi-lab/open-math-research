# Independent final review of the coefficient-one continuation

2026-12-08 JST. Reviewer: the independent geometry/core agent. This is a
mathematical review with exact fixed-size algebra and a static review of the
literal-equation checker. It is not a Lean kernel check, and it does not
establish global literature priority.

## 1. Reviewed snapshots and outcome

The following final snapshots were reviewed:

| File | SHA256 |
|---|---|
| `../PROOF.md` | `8225bc8e69b0a6a5b2ed86fd9c7f2c37a740afbbfe8e4a880d4b88c16e6d79af` |
| `../arithmetic/COEFFICIENT_ONE_TAIL.md` | `deb0e30c91bfb2f4d66ad74ccdcc589894478179a8978255a8e96fe86dacbbc5` |
| `../root/EFFICIENT_THREE_ROW_GADGET.md` | `ab0adec360c14a85547de54497b9325dc8d14fee2a1fc2371d7afc4b484335c8` |
| `../root/verify_efficient_literal.py` | `38bb3896424e084c6f430653bab19eba7a68d00dbd7fa1f2310975cab456bb76` |
| `../root/EFFICIENT_LITERAL_CHECKS.json` | `7ccd26c3422f990019e7b932b555b1b7b458a785ed3016589c13eba9db84b076` |

**Outcome:** no substantive mathematical gap was found in the stated
coefficient-one tail theorem, its local geometric gates, or its transfer to
the bounded original tangent witnesses. The core and detector hypotheses are
matched correctly. The text explicitly retains the incomplete status of the
full parent and the obstruction at and below a squared within this family.

The main exact threshold applies to odd a>=17. The simpler displayed bound
has the separately retained hypothesis a>=101. The arithmetic note also
identifies a13, the conservative a15 cap exception, and the previously proved
range without conflating those scopes.

## 2. The exact local certificate and its uniform content

I reconstructed H, its rational left kernel L, and V from the five nodes and
the two actual marked first rows, independently of any saved Schur matrix.
The file `verify_efficient_star_gadget.py` was run successfully and writes
`EFFICIENT_STAR_FIXED_CERTIFICATE.json`. The exact identities include rank
H=5, L H=0, X A=0, rank[V_1,V_2]=2, and
det[V_1,V_3,V_4]=-63099/10625.

All eight Cauchy--Binet coefficients of det(V D^n A) match the root proof.
The n=1 and n=2 values are strictly negative. For n>=3, the negative 40^n
term strictly dominates the positive 30^n term, and the negative 24^n term
strictly dominates the combined positive 20^n,12^n,10^n terms. The remaining
terms are negative. Thus the all-exponent conclusion is proved symbolically;
it is not inferred from testing a bounded interval of exponents.

The three cases for repetitions of the first index are exhaustive and use
the same local covector whenever that index repeats. In particular the
single-exponent isomorphism alone would not have sufficed, but the explicit
two-node and three-node responses supply the required stronger assertion.

The group counts in both ranges of the efficient decomposition are integral
and nonnegative under the stated congruence and 5d<=3n. The rank of the
ordinary first-row matrix and both two-stack ranks follow directly from the
private coordinate pairs. A full residual detector in a star-only family
also forces the first rows to be independent: a first-row dependency would
produce persistent dependent equations of all four types, including their
reserved inhomogeneous parts.

The hierarchical determinant has a unique largest scale exponent vector.
At each stage, a subset of a prescribed size with maximal sum of distinct
weights is uniquely the subset of the largest remaining weights. Its
coefficient is a product of local minor polynomials in independent group
variables. This verifies the simultaneous, arbitrary-ideal argument and
avoids replacing the actual factor family with independently adjustable rows.

## 3. Full-surplus nu3 lift

The incidence argument for the ordinary reserve W is valid. The no-zero-
column condition excludes eigenvectors in ker X0. For non-eigenvectors the
bad incidence excess is exactly 2d-n-1, strictly negative in the stated
range. This proves both transverse conditions on a common nonempty open.

For rows in the algebraic annihilator W^perp, the rank-zero functional stratum
is absent. The rank-one projective stratum has dimension at most d, including
the exceptional eigenvalues and the subspace P(W). Its incidence excess is
d-n/2<0, while the rank-two stratum has excess at most -1. Thus both E
matrices are generically invertible with the same Y. No Hermitian or
positivity assumption is used in these algebraic annihilators.

The E-only equations have zero right side on the tested reserved tensors and
do not involve ordinary star-strip variables. The old special gadget is on
disjoint first coordinates. Consequently the homogeneous system has exactly
rank 3a, and the count 4+k0+n/2=(3a+gamma)/4 leaves the full gamma residual
rows. There is no loss of two rows.

The restriction of the first reserve to the special line plus W is also
respected. With at most d active first indices, the flag incidence of their
ordinary vectors contained in W dominates both the independent-vector space
and Gr(d,ker X0). The nonzero detector condition therefore intersects the
transverse-W conditions. The case of gamma active first indices really is
only the pure first-axis ideal; its fixed-exponent ordinary map is onto by
the fixed block certificates. Choosing W as a generic complement to that
kernel handles this case separately. The gamma=1 case is included with W=0.

These conclusions agree with the independent review by the literature agent.

## 4. Same mixed factors, exact core, Borel reduction, and cross heads

Transporting an independent named reserve basis to a fixed abstract basis is
an allowed change of the pure first basis and actual factors. Each test thus
defines a nonempty open in the same irreducible restricted mixed-factor
family, rather than choosing unrelated mixed points for different final
blocks. The finite common-open intersection is legitimate.

The expected-core input is the pair-core criterion, not the separate
saturated-core formula. Its hypotheses are stated as
T=max(2,ceil(2k/p)), T<=b, and b^2-k>=T(b-1). Summing the exact local pair
coranks gives the expected central tangent dimension, and the same
conditions ensure independence of all three pair-product lists. The direct
tensor-sector identity then gives dim K=Z. Independence of the individual
mixed first vectors is neither asserted nor needed.

The inherited Borel reduction acts on a projective bad-plane locus and on
the full intrinsic family of actual head blocks. Its shear confinement and
coordinate lower-ideal conclusions apply with the same fixed supports.
Every required ideal is excluded by the new detectors. The homogeneous
injection and original cross-head commutator opens are nonempty opens in the
unrestricted pure-block parameter family and coexist with the stacked minor.
Thus the resulting zero conormal is for the original tangent matrix.

The positive value [Z-gamma*q]_+ is correctly scoped to the restricted family;
the main theorem uses only its zero case to prove an unrestricted actual
full-rank witness.

## 5. Threshold and parity arithmetic

The two upward quadratics in the long support b are correct. Their upper
roots are exactly the displayed B1 and B3, after retaining b>=3 and b>=4.
These lower support bounds also enforce the original degree condition
gamma<=s-3. At a>=17, the explicit evaluations at b=(a-7)/2 and (a-5)/2
prove that each cap interval contains its required positive residue class.

The critical identity gamma*q-Z=sigma is exact. The first width in each
parity is the ceiling q=ceil(Z/Gamma); its slack is less than Gamma and its
denominator is larger than Gamma, so its stated point count is critical.
At all subsequent widths of that parity the actual surplus decreases in
steps of four, and every geometric gate improves. This supplies all widths
in each parity rather than an infinite sequence of selected certificates.

The expansion Gamma_nu=a/2-c_nu*sqrt(a)+O(1), together with
M_nu=C/(2Gamma_nu)-(a-2)/2 plus parity rounding, gives the coefficients
sqrt(3/2) and sqrt(7/2). Taking their maximum proves the claimed leading
coefficient-one tail. It does not prove an O(a) additive error.

The simpler bound was checked algebraically. For u=ceil(sqrt(a)), its key
polynomial expansion and both lower bounds are correct. They force the
critical surplus below s-u-2, hence b>=u+3. The uniform margin
(b-2)^2-7a/8>0 implies the pair-core condition for either regime. The
hypothesis a>=101 is used explicitly in that estimate.

The optional width-one improvement is isolated from the main direct theorem.
With delta=G+2, its candidate target count is exactly one more than the fixed
G direct count. It is critical precisely before the strict companion
threshold displayed in the note; at that threshold the direct construction
replaces it. The endpoint ceilings and the index shift by one in the nu3-to-
nu1 orientation are correct. Thus no unproved width-one input is required
for the primary M=max(M1,M3) theorem.

## 6. Original bounded factors and generic rank

The grid argument uses a nonzero maximal minor of the original polynomial
tangent matrix, whose entries have degree two. Its individual degree is at
most 2N, so the grid of 2N+1 values in every coordinate cannot annihilate it.
This avoids applying the degree bound to a rational Schur numerator. The
resulting factors are fixed before the arbitrary target tensor, exactly as
in the pinned parent quantifiers.

Surjectivity of that derivative gives dominance of the sum map; its
constructible image contains a nonempty open. The parameter-dimension lower
bound for r-1 rank-one terms excludes smaller generic rank. This proves the
generic-rank assertion without claiming that every tensor has rank at most
r or confusing tangent expansions with nonlinear rank decompositions.

## 7. Literal controls and the retained boundary

The root checker was inspected statically. It imports the pinned original
radial/mixed-equation engine, supplies actual factor arrays, and retains the
core-tail corrections. It does not pass a desired Schur matrix to that
engine. Its cache uses one common mixed tuple across the four ideals of each
configuration. The saved report records sixteen passing literal systems over
the prime 1000003, including full nu3 E elimination at (a,gamma)=(31,11) and
(61,21). Those finite controls supplement the proof; they do not establish
the all-dimension assertion by extrapolation. I did not rerun that broader
checker during this final review because the fixed certificate had already
been independently reconstructed and no remaining numerical discrepancy was
identified.

The equal-reserve obstruction was separately reviewed. Its generic-to-special
argument is valid on the same irreducible restricted family, and the exact
one-dimensional support case closes the even-width exception. The missing
plus sign originally seen in its core-capacity display was reported and is
now corrected. The boundary at a squared plus one and the smaller-reserve notes
remain conditional detector reductions, not additional span theorems.

The corrected coordinate-mark fork reduction is saved in
`COORDINATE_MARK_FORK_REDUCTION.md`. It excludes marked first cells and, at
the precise stated thresholds, two-marked-long cells. It bounds the union of
marked-leaf profiles, not the number of marked leaves. The full coordinate
face examples show that all k marked leaves can occur at once. Its remaining
actual detector statement is explicitly unproved.

No change to the target parent, no claimed completion below the proved tail,
and no global priority assertion is used in this continuation.
