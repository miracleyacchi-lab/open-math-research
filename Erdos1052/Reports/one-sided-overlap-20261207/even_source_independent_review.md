# Independent review of the one-sided edit reduction

Reviewer: `/root/even_source`. Date: 2026-12-07 JST.

The complete local `edit_rigidity_audit.md` was read independently. No error was found in its new elementary one-sided deduction or the stated source-band witness constants. This review is conditional on the inherited source-scale phase theorem, whose full moving-gcd proof is audited separately by the other reviewers.

For E_old=F(P minus P')-1, s the minimum of the four source logarithms, and M their maximum, direct cancellation gives

    E_new <= (1+E_old)(1+exp(-s))^2-1
          <= 4 E_old + 3 exp(-s).

Every coloured edit is a subset of one of these genuine edits, so

    1+exp(M) E_edit
       <= 4 exp(M-s) (1+exp(s) E_old).

Thus the exact additive constant log4 in the bound for L is correct. Positivity, empty edits and unequal source sizes cause no exception. Mere bounded-ratio comparability is insufficient to get L=o(M); the new qualitative corollary correctly requires M-s=o(M).

If inherited phase change implies L>=epsilon M and s>=(1-epsilon/2)M, then

    1+exp(s) E_old >= exp(epsilon M/2)/4.

For exp(epsilon M/2)>=8 this implies
E_old>=exp(-s+epsilon M/2)/8. The stated old-prime bound follows from
F(U)-1<=F(U)log F(U)<2 sum_U(1/p)<=2|U|/min U
and |U|<=a<=M/log2. The factor is 16M/log2. Once this factor is at most exp(epsilon M/6), it yields p<=exp(s_b-epsilon M/3), where s_b is that prime's actual old-source logarithm. Since M>=s_b, the last inequality to b^((1-epsilon/3)n_b) is in the correct direction. Shrinking the inherited positive epsilon if needed makes epsilon<1 harmlessly.

The common-core identities in Section 5 also check directly. Let d=Y+H(C), k=X-W(C), D=5^k R_C-2^d. Exact cut cancellation gives J_a=2^(a-d)D; the second endpoint has the same d,k,R_C, so J_a'=2^(a'-a)J_a. Here D is a positive odd integer and a>=d. The two proposed same-base linear polynomials are therefore proportional, and fail the coprimality hypothesis of the moving-gcd theorem. This is an actual algebraic obstruction, not an inference from finite testing.

The bounded-five-source compactness argument used in the consecutive-sequence corollary is also valid: at fixed X, |D5|<=Y. If e escaped, a bounded-size support subsequence would have a finite stationary core plus escaping labels, hence limit abundance equal to a rational with no 5 in its reduced denominator. The required limit 2^(Y+1)/5^X has a 5 in its reduced denominator, since X>=1. Contradiction.

No claim that arbitrary exact pairs have the required small losses is justified or made. No new formal verification was performed.

## Final integrated-report review
The complete integrated README and REVIEW were read independently before publication. No substantive error was found in the stated new propositions or their scopes. Reviewed versions:
- continuation_report_README.md: 19304 bytes, SHA-256 58222718ea4de796c8d7d116e2b8e86db98b7e332f93157992cc1bda31178d75.
- continuation_report_REVIEW.md: 5146 bytes, SHA-256 006f94eb6577f563587639f330e57a42f93625b814f8c071c1119a96c471e001.

In the quarter-scale proposition, equal ordered phases are explicit and stronger than equal total transfer. The broadened arbitrary-five-exponent scope is sound: U_minus<2 forces z_minus>=0 and H_minus<=a/2, supplying the old cardinality bound; equality of both phases fixes total X and justifies the common charge bound for the destination tail. The migration decomposition is restricted to fixed e, as required. The final cutoff comparison is correctly non-strict.

At fixed e and along a_prime tending to infinity, the defect equivalence follows because log J_a_prime=(a_prime-d)log2+log Delta has two nonnegative terms. It yields d asymptotic to a_prime and the stated exponential core accuracy. Explicitly naming that asymptotic limit would improve quantified readability, but no false inference was found. The source-phase theorem and antichain theorem are clearly marked as inherited. The signed lost-root result retains the 8-not-dividing-e assumptions, and the genuine varying-e liminf argument uses only recurring same-e comparisons.
