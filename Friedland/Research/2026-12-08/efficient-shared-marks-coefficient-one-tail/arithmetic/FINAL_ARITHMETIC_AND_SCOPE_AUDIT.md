# Final arithmetic, core-bound, and quantifier audit

2026-12-08 JST. Independent review by the arithmetic/proof-inventory agent. No GitHub files were changed by this agent.

## Reviewed result

The integrated `../PROOF.md` reviewed here has SHA256

`8225bc8e69b0a6a5b2ed86fd9c7f2c37a740afbbfe8e4a880d4b88c16e6d79af`.

Its main direct theorem applies to every odd a>=17 at every m>=max(M1,M3), with the explicitly rounded caps and roots. The simpler bound a^2+4a*ceil(sqrt(a))+4a is asserted only for a>=101. Both width parities are included. The main theorem does not depend on the optional width-one improvement.

**Audit conclusion: pass for the stated mathematical scope.** This is not a Lean-kernel verification or acceptance of the entire original parent.

## 1. Geometric inputs and the core gates

The full nu1 and nu3 detector proof in `../core/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md` was read independently. In particular:

- The overlapping five-slice/two-mark gadget has a uniform scalar determinant proof and a simultaneous local-minor argument for every repetition pattern of at most three first-index/exponent cells. Counting three residual rows alone would not have been enough.
- The lexicographic scaling argument assigns a unique leading set of columns to each row group. Its coefficient is a product of nonzero local polynomials in independent group variables.
- Both incidence arguments for the nu3 E rows have the stated strict negative dimension excess. Their transversality and detector opens meet in the same irreducible reserve/mark incidence space.
- The pure-first-axis ideal is treated separately when all gamma first indices are active. The ordinary detector is onto at its single exponent, and a generic reserve plane maps isomorphically. This does not presume independent ordinary components for gamma vectors in a space of dimension gamma-1.
- The full nu3 lift retains all gamma residual rows. The provisional construction that discarded two rows is not used in the direct-tail proof.

The restricted-core theorem is applied through its actual tensor-sector identity and exact pair grouping. Under the displayed pair criterion all three pair-product lists are independent and the central tangent dimension is exactly the expected subabundant dimension. The common parameter-space argument permits these core minors to meet all detector minors. Positive restricted corank is never identified with the unrestricted generic corank; a zero restricted corank supplies the required original full-rank witness.

## 2. Exact ceilings and the coefficient-one tail

All identities in integrated Sections1,2,6 were checked. The critical surplus is determined by the integer ceiling, is independent of a later choice of h, and decreases in steps of four within a parity. At the two stated roots, the degree condition gamma<=s-3 and every pair-core hypothesis hold. At every lower positive surplus they improve. Thus the argument covers all later widths, including surplus transitions, rather than extrapolating a fixed mixed count.

The asymptotic constants are sqrt(3/2) and sqrt(7/2), not arbitrary fitted values. They follow from the two explicit square-root core roots and the bounded congruence rounding. Their maximum gives a^2+sqrt(7/2)*a^(3/2)+O(a).

The clean a>=101 bound has a fully symbolic integer proof in `COEFFICIENT_ONE_TAIL.md`, Section4. Its positive polynomial margin is at least a(19a-1789)+4*ceil(sqrt(a))+26. No scan is used to establish the uniform inequality.

The optional width-one section was reviewed separately in both orientations. The target companion index is q in one orientation and q+1 in the other. The budget gaps are strictly positive. The candidate is replaced by the direct construction exactly when it becomes one point excessive. Both the lower and upper critical-count gates are accounted for. These optional values are isolated from the primary direct-threshold table.

## 3. Original bounded-witness quantifiers

Integrated Section7 was compared with `../sources/ASSIGNED_PARENT_CONTEXT.lean`. The proof returns to an N-by-N minor of the original tangent matrix, with integer polynomial coefficients and degree at most 2N. It does not apply the grid argument to a rational Schur numerator. A nonzero value on the grid {0,...,2N} gives factor entries in Fin(2N+1), fixed before the target tensor is quantified. The subsequent complex linear preimage may depend on that target.

The generic-rank conclusion uses dominance of the rank-r polynomial parametrization and the strict parameter-count lower bound for r-1. It makes no assertion about the rank of every tensor. The remaining original-parent hypotheses hold on this large odd square range, and the excluded small formats are not silently folded into the new theorem.

## 4. The lower barrier and conditional alternatives

`EQUAL_RESERVE_CORE_OBSTRUCTION.md` proves that the equal-codimension-critical-surplus head/core family fails for every a<=m<=a^2 with odd a>=7, for every admissible h. This is a limitation of that family, not a counterexample to the rank conjecture. Its generic-to-special step is valid because the original tangent matrix is polynomial on one irreducible parameter space and rank cannot increase at a specialization.

The only potentially successful equal-reserve choice at the recorded boundary a=1 modulo eight, m=a^2+1 has h=(a-1)/2, nu1, and one-dimensional mixed long supports. Its exact core count matches gamma*q; the required detector is not supplied by that arithmetic equality. Likewise `SMALLER_RESERVE_POSITIVE_REDUCTION.md` labels its near-square targets conditional on a new row-space theorem. Neither conditional reduction is counted as established coverage in the integrated main result.

## 5. Executed independent controls

`check_core_obstruction.py` passed all targeted exact integer controls: twelve first dimensions, forty-eight all-h core-formula controls, and five explicitly conditional smaller-reserve targets. Its output is `CORE_OBSTRUCTION_CONTROLS.json`.

`check_coefficient_one_tail.py` passed seventeen first dimensions, thirty-four direct parity caps, and fifty-one strict bridge endpoint controls. It evaluates every square-root ceiling using integer arithmetic. Its output is `COEFFICIENT_ONE_CONTROLS.json`. The primary comparison table is `DIRECT_THRESHOLD_TABLE.md`; optional width-one thresholds are in `OPTIONAL_BRIDGE_TABLE.md`.

These controls check reported endpoints, margins, residue classes, and exact counts. The arbitrary-dimension conclusions follow from the symbolic proofs, not from the tested list.

## 6. Source and priority scope

The old comparison column is the sufficient project threshold pinned in `../sources/PREVIOUS_QUADRATIC_ARITHMETIC.md`. It is not the best possible threshold known in the literature, and the table makes no literature-priority assertion. The existing even-dimension, small-dimension, and concurrent sufficient families retain their original scopes. No claim that all research has been exhausted, that every pre-tail format is open, or that the full assigned parent is solved is made here.
