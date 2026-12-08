# Independent review of the nonzero-tail nu3 reduction and receivers

2026-12-08 JST. Reviewer: the actual-pair mixed-route agent, independently
of the nu3 component's author. This is a mathematical and exact symbolic
audit, not a Lean verification. No file in `round4/nu3/` was modified by
this reviewer.

## Verdict and precise scope

**PASS within the stated scope.** The actual nonzero-tail reduction,
uniform chain-block homogeneous ranks, local simultaneous monomial
receiver theorem, and block-assembly arithmetic are justified. They do
not yet prove detection of every high-projection or stripe fixed plane,
and no enlarged universal nu3 theorem or opposite-parity critical-width
tail follows solely from these results. Both reviewed notes explicitly
retain that limitation.

The exact reviewed SHA-256 values are recorded in
`NU3_REVIEW_CHECKS.json` under `reviewed_sha256`. This review is valid only
for those snapshots; a later change requires a new readback.

| Reviewed artifact | SHA-256 |
|---|---|
| `NONZERO_TAIL_PAIRED_REDUCTION.md` | `c9036c148a88bd558b2856bc9d6e9ea055bd0f4f06302c228606124b75319252` |
| `GEOMETRIC_PAIRED_SCALAR_RECEIVERS.md` | `2b8e3393ef0926b102d82ee8b4267fcf938ab21513e9c765a25ca9eb610f106f` |
| `verify_geometric_receivers.py` | `a1c0db0c5b612f65cfef1cd2e03accf4b89c73321964591932516e943349b909` |
| `GEOMETRIC_PAIRED_CHECKS.json` | `33bc1e9ba65891cd34c410ac9ff02176256d03e7658c8d640a2420a68c448c03` |

## 1. Original equations and source corrections

I checked the representation against the frozen
`next_round/geometry/sources/EXTENDED_CORE_BORDER_AND_SCHUR.md`, whose
original Git blob is `4de8cff192e6416b8e4f0ffe8ad3154809bb13c4`.
Multiplying the pure radial equation by its two actual differences and
then dividing by `(T-t)^2` gives equation (2) of the reduction note with
the stated signs.

The reserved strip columns have the distinct leading degrees
1 through 2s-1. Their annihilating functional has the displayed zero
range and alternating upper coefficients. The four new special columns
therefore have coefficients `1,t^(s+1),-t^3,-t^2`, giving exactly

    p_0 + D^L p_1 - D^3 q_0 - D^2 q_1 = -g(F).

The mixed head variations in y_0 and z_0 are respectively
`-F_i(Y_i,e)-t_i p_i(e)` and `-F_i(e,Z_i)-t_i^2 q_i(e)`. Consequently
both corrections in equation (8) are necessary and have the reported
negative signs. The quotient class in equation (10) is independent of
particular solutions because their differences give precisely im R.

For the isolated B-special sources, substituting the actual corrections
gives the cancellation after replacing q_e by
`q_e + D^(l-2) alpha`. The resulting quotient images are `pi D W` and
`pi W`; there is no uncorrected extra source. The displayed range
`3<=l<=s-1` must be retained, so the l=4 variant is available only for
s>=5.

## 2. Chain blocks and all repeated-first-index patterns

I recovered v and w as exact rational nullspaces of `[X;XD]` and
`[X;XD^2]`, normalized at their first entries, independently of the
closed-form columns used in the author's verifier. They agree with the
recurrences in the note.

All five claimed symbolic support minors were verified. Their factored
forms are nonzero for z=2^L>=16 by the given explicit inequalities.
The symbolic formulas for `XD^e v` and `XD^e w` were also verified as
polynomials in q=2^e. The four distinct Vandermonde bases and the excluded
zeros of their scalar factors prove the uniform scalar surjectivity for
all allowed n, rather than just for tested exponents.

The support choices belong to ker X. The complementary minors imply
that the quotient is injective on the indicated coordinate supports.
The three-column patterns for seven slices and all partitions of five
for nine slices are covered; smaller sets follow by extending and then
restricting a set of columns. Generalized Vandermonde independence on
positive nodes permits exponents to coincide between different first
indices, while keeping them distinct within each repeated first index.

The L>=4 matrix identities are valid as linear algebra. Their application
to the actual global reduction also retains its s>=4 condition and needs
the block's b slices to fit inside the global a slices. A nine-slice
matrix check at L=4 is not a nine-slice embedding into a=7.

## 3. Perfect blocks, assembly, and common first reserve

The four-slice perfect block uses the original nonzero E-tail equations:
its two E rows kill p_1 and q_1, and the star equations have generalized
Vandermonde exponents 0,2,3,4. Thus its twelve homogeneous variables
vanish; no E-tail variable was discarded by hand.

For B=(a-gamma)/4, representing gamma as B entries from {0,1,3,5}
gives exactly the listed 4-,5-,7-,9-slice blocks. The condition
`gamma <= (5a-20)/9` is exactly `5B-gamma>=5`, which supplies the upper
bound needed in the parity-different branch of the construction. The
mark count is `(3a+gamma)/4` and the sum of the actual common-reserve
dimensions is at least gamma.

The hierarchical scaling argument uses one actual scale per block and
the same first covector for all cells with a repeated first index. The
weights `Mi+n_d` are distinct, so the successive lexicographically leading
column assignments are unique. Their coefficient is a product of the
proved local nonzero minors. Independence of the chosen first covectors
is another nonempty open in the same parameter space, and therefore can
be imposed simultaneously. No independent artificial response columns
are introduced.

## 4. Fixed-plane classification and the remaining obstruction

The first unipotents force every fixed d-plane with d<=delta into the
common first reserve. The independent diagonal tori make it coordinate,
and the remaining unipotents impose exactly the described lower-ideal
closure. At d<2rho+1, a special cell must have first and opposite long
indices zero. Two special orientations would already require at least
2rho+1 cells. The resulting zero-, one-, and two-special-cell list is
therefore complete under the stated inequalities.

This classification is not detection of those planes. A special stripe
also carries a full reserved row. The safe actual monomial range has
only s-3 consecutive projection labels, whereas the stripe row has rho
entries. Beyond that range, equation (5)'s interpolation remainder is the
actual forcing. The notes correctly withhold a high-projection and
full-stripe detector theorem. The scalar receiver theorem cannot be
substituted for this missing input calculation.

## 5. Independent executed controls

Command:

    OPENBLAS_NUM_THREADS=1 python -u round4/mixed/verify_nu3_review.py

The independent checker passed:

* 126 reserved annihilations and 36 new-tail coefficient checks;
* 165 safe scalar-column and 90 isolated-special-column checks for
  s=4,...,12;
* five exact symbolic support minors and eight symbolic Vandermonde
  column identities;
* direct support-vector membership checks;
* 8,625 exact admissible block-assembly pairs for odd a=9,...,501.

These finite radial and arithmetic controls supplement the uniform
proofs; they do not establish an unproved large-projection claim. The
reviewer also read the author's literal-factor verifier and its report,
including the exact rational first-covector basis used for modular
lifting. I did not rewrite or rerun that verifier into the author's
directory.

The only requested changes were the two small range clarifications
recorded above. Both were incorporated by the author and read back before
the final hash binding. They do not alter the proofs or enlarge their
scope. The final independent checker was rerun against these snapshots.
