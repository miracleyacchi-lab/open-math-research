# Final mathematical release review

2026-12-08 JST. **PASS within the stated paper-theorem scope. Literal H2 remains open.**

## Exact reviewed version

- `PROOF.md`: 28,819 bytes; SHA256 `e17e95b25f0bc442267b3496de325e43b381de48eddbe279828a2f781329ae23`; Git blob `1cd7d3d77654808590e67e6418d7d1968a29332d`.
- `TARGET_H2.txt`: 1,386 bytes; SHA256 `24d71394b6182ab2fc29614713d9ec6a681b0556746590ae44bd7d98c4dba77f`; Git blob `b9ea54b770ec502f2dc5884bfa3e4178546b9985`.
- Read the entire assembled master, `GRID.md`, `STRUCTURE.md`, and `CHAIN_LIMITS.md`. The last note's updated direct-cross valuation argument was explicitly checked: for beta=2, v5(2^N+1) is zero unless N=2 mod4, when it equals 1+v5(N); for beta=5, v2(5^N+1)=1.

This reviewer developed the protected-cut derivation in parallel and then reviewed the assembled master; the grid and finite-menu assembly were assessed separately from their author. This is an internal mathematical review, not an external peer review or a Lean/kernel verification. The exact standard-library checker described below does not import the primary SymPy checker.

## 1. Literal target and actual-source prerequisites

The target file is identical to the established literal H2 blob. Its odd-e congruence is an implication, not an added oddness assumption. No original congruence or divisor filter was removed.

The (E) source setting is correct. Every ordinary prime has valuation one on the right, so it has exactly one supplier on the left. Children are strictly smaller ordinary primes, and distinct source factors have disjoint complete descendant forests. The protected-factor proof uses this strong disjointness, including descendants, rather than incorrectly assuming that coprime source integers alone have disjoint descendant sets.

The exact abundance identity gives F(P)<2, hence F(A)<2 for every ordinary subset. The total five-source combined charge is e log5+O(1), with direct factor 2 handled separately. The theorem consistently concerns combined 5-adic/2-adic charge and does not silently convert it into own 5-adic charge.

## 2. Fixed-polynomial truncation audit

The Subspace Theorem product is correctly normalized. For primitive z=(L,1,x,...,x^d), the selected form systems are independent, and their unnormalized product is exactly ((L-Q(x))/L)T. The degree is fixed, the height is O(x^d), and the assumed exponential deficiency dominates the O(g) factor. The finite union of proper subspaces therefore yields finitely many fixed rational polynomial possibilities L=P(x).

The second Subspace Theorem application justifies v_gamma(P(beta^g))=o(g), while the lowest monomial gives v_beta(P(beta^g))=jg+O(1). These valuations give the frontier exponent d-j. Coefficient agreement then forces P to be an exact leading truncation of Q with negative largest omitted coefficient.

The master includes the necessary j>=1 clarification: a nonempty high complement cannot persist for fixed t>d, because every label is <=Q(x). Empty complements are handled separately in the low-prefix law, and no minimum over an empty set is used.

The analytic input is the fixed-form p-adic Subspace Theorem from Evertse's May 2011 lecture notes, Theorem 1.1. This reviewer retrieved its full primary PDF text. All resulting exceptional thresholds are ineffective and depend on the fixed polynomial and scale. No uniformity in moving polynomial degree is asserted.

## 3. Protected factors and classical alternation

The general companion gcd criterion is valid. A nonconstant monic common divisor of a truncation and the actual companion has constant term +/-1, beta-adic valuation zero, gamma-adic valuation o(g), and exponentially growing absolute size. It therefore has an ordinary prime divisor eventually. Such a prime cannot simultaneously be supplied by the companion source and belong to the selected factor's frontier.

For the five orientation, nonempty U makes L even. Thus odd P(1) excludes P(5^g), and P(-1)=0 gives the protected factor X+1. The ordinary part (5^g+1)/2 is greater than one for every g>=1.

The broad alternating-divisor criterion is sound. A monic nonconstant A|Y^K-1 with odd K and alternating nonzero coefficients +1,-1,...,+1 has A(1)=1, no real roots, and even degree. Therefore A(-X) is monic and its companion contains X+1. Upper partial sums are 0 or 1, supplying exactly the two exclusions.

For arbitrary fixed coprime odd u,v>1, the representation function r(n) for iu+jv=n is 0 or 1 below uv. The identity a_n=r(n)-r(n-1) proves the required partial-sum property through degree (u-1)(v-1). Polynomiality and divisibility follow from the least common multiple of Y^u-1 and Y^v-1. The coefficient alternation is explicitly attributed to the prior numerical-semigroup literature (Moree 2014, Theorem 11 and Corollary 2); the paper does not call that classical fact a new discovery.

The primitive two-prime and prime-power-substitution corollaries are correct. The R=105 truncation is correctly retained as a limit on an unrestricted primitive-factor extension, not presented as an actual forest or H2 counterexample.

## 4. Grid theorem and finite maximization

The general grid identity telescopes exactly. Coprimality of the two axis endpoints ensures every interior generator pair is coprime, even when either step is composite. Interior substitutions preserve the analytic hypotheses because their exponents are fixed multiples of g and tend to infinity.

The explicit companion paragraph closes the source-level point: for an interior cell, Y+1 is supplied by the lower-left grid rectangle. D_(u,v)(Y) is congruent to 1 modulo Y+1, and Y=5^h has v2(Y+1)=1 and an ordinary factor. No assumption of three-generator coefficient alternation is introduced.

The degree weights A_i C_j sum to K. Each local scale is converted correctly to the common cutoff 5^(te). Only finitely many genuinely disjoint packet forests are added for a fixed grid, so their combined charges sum and the liminf bound follows. The total charge identity gives the complementary high-prefix upper bound.

The refinement comparison with a concatenated quotient chain is valid. The grid splits positive degree weights and therefore increases sum min(t,weight). The stated strict interval follows because the last axis increment is largest. The four-case formula for one step on each axis is correct; the final wording specifies comparison with the better of the two orders of those fixed steps and avoids claiming optimality over all prime refinements when a step is composite.

Splitting composite axis steps and sorting prime factors in nonincreasing order yields simultaneous pointwise domination for all t. The adjacent-swap proof balances two entries with unchanged total; tensoring preserves this domination. A prime-ordered split of K with all powers of a prime assigned to one axis reproduces an optimal one-dimensional chain before grid refinement. The full primitive-envelope claim is correctly limited to at most two distinct primes.

Section 8A handles overlapping decompositions correctly: their bounds are maximized, never added. The number of coprime splits of fixed K is finite. A pointwise finite maximum does not require one split to dominate for every t. For a fixed finite menu K<=B, taking the maximum of finitely many e-thresholds gives the stated uniform inequality, even when different K divide successive exponents. The paper explicitly fixes B before taking e large and does not substitute B=e.

## 5. Structural and variable-factor notes

The exact all-subset inequality in `STRUCTURE.md` follows from disjointness of the minimum-label downward prefix and the selected subset, the finite parameter E_D, and the total telescope. Its constants and simultaneous quantifier over all subset cardinalities are correct. The sorted-multiplier relation S_k+x_k<=B and its recurrence are valid. Prior concentration results and exact five-own-valuation results are explicitly retained, and no child-count or path-depth bound is inserted.

In `CHAIN_LIMITS.md`, the uniform cyclotomic magnitude estimate, moving-K support criterion, totient-profile refinement, fixed-divisor diagonal ordering, squared-weight identity, and quotient-chain optimization are correct. The direct-cross term is O(log N) by elementary LTE, so the weaker effective moving-K error tends to zero. The note keeps the stronger full primitive cut theorem conditional outside the established scopes. The H2 consequence gcd(e,105)=1 uses the displayed literal filters correctly; the chain ceiling does not become an absolute exponent bound.

## 6. Independent finite controls

The independent standard-library script was executed twice with byte-identical output. It builds cyclotomic polynomials by recursive exact monic division and generalized two-generator polynomials by exact quotient division, separately from representation counting. It does not import the primary checker or use floating arithmetic to decide polynomial identities.

Recorded controls: 134 coprime odd generator pairs, including 79 with a composite generator; 49,678 coefficient identities; 19,050 nonzero leading truncations; 9,525 protected linear divisions; 28,575 modular parity checks; 134 four-factor identities; 938 chain/refinement comparisons; 55 prime-pair cyclotomic identities; 18 prime-power compositions and 18 complete primitive factorizations; 72 primitive degree-profile controls; and seven companion nondivisions for the R=105 boundary.

- Independent script SHA256: `cae61a5591439bbc98a3fced18d85d4f9d56bfdebec8c6205315c9dc32742c5c`.
- Independent result SHA256: `91135810bb4db20e00bbfcda4c01da0354cb74792c64d7c1bf1f0f3d150361ef`.

These counts overlap. They are not numbers of actual H2 solutions, and no finite control proves the analytic theorem. The mathematical argument is symbolic for arbitrary fixed generator pairs and fixed odd factorization patterns.

## Final disposition

**PASS for the frozen proof and its explicitly stated scope.** No substantive mathematical issue remains from this review. The conclusion is an improved necessary distribution law for actual five-source forests. It does not prove an absolute bound on a or e, control arbitrary changing-factor thresholds, eliminate the fixed-e branch, or solve literal H2. No Lean, kernel, axiom audit, official checker acceptance, or worldwide priority claim is certified by this review.

