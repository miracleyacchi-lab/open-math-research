# Independent review of the first-direction stripe theorem

2026-12-08 JST. Reviewer: relation-incidence research agent, independent of
the first-stripe proof author. This is a paper proof review, not a Lean
verification.

Reviewed source:
`../first_stripes/FIRST_STRIPE_CLASSIFICATION_AND_RECEIVERS.md`.
SHA-256: `06bee5f73c0ea15b17c5066f8da2c16948e8a3525b24e9e75f2f40bce0d32bb5`.

**Verdict: PASS for the stated classification and first-stripe detector,
under the inherited actual paired-model equations.** No full universal
beyond-reserve claim is approved by this review. The source correctly
retains the unresolved inside-W small-projection family.

Checked independently:

1. The actual mixed tangent sum for each diagonal long pair depends on
   its entire first-row span H_e. This includes the full first arm and
   both long arms after head extension. Thus the effective flag stabilizer
   is legitimate even when individual marked first rows change.
2. The conormal sector table uses W0 for star-reserved sectors, W for
   E-reserved and cross-special sectors, and zero for special diagonals.
   The extra epsilon=4 W0/W direction is not incorrectly discarded.
3. The complete first flag preserving W subset W0, the two long posets,
   and the triangular lower-closure counts yield precisely the stated
   first stripes when delta<gamma<min(2delta+1,2rho+1). The union count
   delta+rho+1 excludes simultaneous first and long stripes.
4. Projection size j<=E+1<=d<=B<=rho-2 justifies every actual monomial
   response. This is the safe divided-difference range, so changing
   block nodes by positive scales introduces no hidden interpolation
   overflow. Reserved core-tail corrections vanish for every first
   covector, including those outside W.
5. On any odd chain, the recurrence for [X;XD^r] has a one-dimensional
   kernel for every nonzero integer r, because 2^r!=1. The saved four
   Vandermonde columns have rank four for the needed exponents. This
   proves reserve injection and the nonzero one-dimensional quotient
   response on each eleven-slice block.
6. For the coupled ten-slice block, the additional v0 and v0 D^r rows
   restrict to the two chain kernels with determinant t_6^r-t_1^r,
   nonzero for every nonzero r. The E variables vanish. The remaining
   star relation image has the four actual columns in the proof;
   H D^-n C is invertible for n>=4, proving M_n:W0_10->V_10 is an
   isomorphism. This is the correct W0 condition, stronger than a check
   only on W_10. The old perfect-four padding would indeed fail.
7. The 9/11/10 block counts reproduce exactly a, gamma and the original
   number of actual mixed points, with the required H0 subset H1 flag.
   After the full W or W0 base column, the only unspent outputs are
   exactly d-e eleven-block quotient lines.
8. The additional E cells use at most one output per selected eleven
   block. Their weights Mi+n_j are distinct; the lexicographic leading
   term has a unique column choice at each successive row. Its nonzero
   factors use independent block variables, including repeated first
   indices. Block scaling preserves the base image subspace, and the
   full first-basis condition is another nonempty open in the same
   irreducible parameter space.
9. The remaining outside directions are supplied through the surjection
   M_n0:A*->V. Independence modulo the already selected output forces
   their first covectors to be independent modulo W or W0. Extending to
   an adapted flag and transporting by the effective stabilizer returns
   the prescribed fixed plane and mixed tangent space. No annihilator
   condition is imposed on those genuinely outside directions.

The formulas, dimension equalities, source types and exact point counts
were checked from the manuscript. Finite raw controls reported elsewhere
are consistent with this review but are not used as the proof of the
arbitrary-dimensional statements.
