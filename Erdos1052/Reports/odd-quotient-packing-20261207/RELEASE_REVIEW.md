# Independent release review — odd quotient packing

**Verdict: PASS on the mathematics and stated scope.** No substantive
mathematical defect was found in the complete release manuscript. Two
small wording changes below are recommended to remove avoidable ambiguity.

**Reviewer:** `/root/literature_audit`, independent mathematical review agent.
**Date:** 2026-12-07 JST.
**Reviewed file:**
`research/Erdos1052/Reports/odd-quotient-packing-20261207/PROOF.md`.
**Snapshot:** 25,100 bytes; SHA256
`3b5ff02cb764b982fd3e230894141d3348f8ceb982fa8102b41d10c952a3e01e`.

## Scope of review

The manuscript was read in full, including references and limitations.
The main local quotient theorem was checked independently against the
complete proof and standard-library checker in
`prime_escape_independent.md` and `prime_escape_independent.py`.
The root-count original, blob
`11de0a333522d65c72df29d9aca88810720502ed`, was retrieved and read to check
the applicability of its bound in Section 9. The publisher's actual
Theorem 2.1 in Languasco--Luca--Moree--Togbé was opened and checked:
https://doi.org/10.1007/s12188-025-00293-9 .
Retrieval reference: `turn714526594view0`.
No new broad literature search, Lean run, large-source factorization, or
repetition of the separate historical audit was performed.

## Findings

1. **Theorems 1 and 2:** the only local hypotheses needed are ordinary
   admissibility of the odd quotient and the local five-charge bound.
   Cancellation includes the direct five-adic valuation. Neither full
   source admissibility, exact E, nor F<2 is used. The normalized ratio
   handles negative a-H correctly. The all-leaves-high path partition
   uses complete forests and gives the stated bound (2B+4)/2^m. The
   rational contradiction is strict under the non-strict threshold
   inequalities. Empty forests are excluded by the conclusion's threshold,
   rather than silently assumed absent.

2. **Finite thresholds and alphabet:** delta is a positive exact finite
   rational minimum. The elementary G0, A0, m0 satisfy both thresholds.
   The chosen m is automatically at least 2. Pure leaves have distinct
   prime exponents; mixed pairs satisfy h+2w<=m-1. The count
   pi(m)+floor((m-2)^2/4)<=floor(m^2/4) is valid. The bound concerns
   pairwise disjoint complete forests, not merely disjoint root sets.

3. **Matveev refinement:** the cited positive-rational multiplicative
   theorem has exactly the form used in equation (15). All bases in the
   application exceed one; their logarithmic heights have the stated
   values. The zero exponent at w=0 is removed, all remaining coefficients
   are bounded by a0+3B+1, and the expression is nonzero. Independence of
   the bases is not required. The loose coefficient
   708588000000(a0+1), the conversion from natural to binary logarithms,
   and the stated integer G all dominate the required quantities. The
   O_a0(log^2(B+2)) assertion correctly retains its disjointness hypothesis
   and includes only finitely many additional small distinct indices.

4. **Coprime extensions and density:** the binary gcd identity and LTE
   prove coprimality of the quotient integers without requiring the
   individual full sources to be admissible. Their product divides the
   joint source. The largest-common-vertex argument proves actual double
   supply, even when the common leaf is not the collision vertex. Equation
   (21) follows from the finite leaf coloring and Cauchy--Schwarz. The
   restriction N>=1 is explicit; if the alphabet were empty, Theorem 1
   would already leave no qualifying member. Incompatibility of joint
   sources is never turned into nonexistence of the individual quotients.

5. **Exact E and root layer:** the relative charge identity includes any
   increase in the source five-adic valuation. The root-layer identities
   are applied under exact E, and the imported root count is used only
   for a>=64 with V<=a and ordinary five charge <=K. The constants for
   even and odd a, and the descendant dyadic-charge lower bound, are
   correct. Internal vertices are explicitly not assigned the root-only
   h=1 condition. No unsupported depth or exponent upper bound follows.

6. **Numerical table:** all eight displayed rows were independently
   recomputed using Fraction, integer bit lengths, and exhaustive trial
   division. The least A, least m, M, and exact alphabet cardinalities
   all agree. The actual leaf lists and rational gaps are saved in
   `prime_escape_release_table_check.json`; the primary audit code and
   output were not imported for this calculation.

## Two precise wording patches

These do not change any theorem or computation.

- Section 0: replace “It did not bound the labels of newly appearing roots
  or their paths” with “It did not give upper bounds for the labels of
  newly appearing roots or for their paths.” The prior moving-root theorem
  did provide a lower bound for root labels.
- Section 7: replace “For an odd divisor a0 of a in the sense a/a0 odd”
  with “For any divisor a0 of a with odd quotient a/a0.” The baseline a0
  itself may be even, as in the numerical examples.

## Release conclusion

The paper proof and its external dependency are separated appropriately
from the finite verification. The supplied numerical evidence is not
represented as a proof of the analytic theorem or of H2. The surviving
possibility of infinitely many individually admissible, pairwise
incompatible extensions is explicitly retained. General H2 and Erdős
#1052 remain OPEN.

**Signed:** `/root/literature_audit` — independent release review completed.
