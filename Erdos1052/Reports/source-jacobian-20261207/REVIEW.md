# Root review and integration record

2026-12-07 JST. Status: **PASS for the stated mathematical partial results; the original H2 is not proved.**

## 1. Source-lift proof

The root investigator independently expanded the coefficient derivative and the recursive derivative, then checked the ancestor formula

`epsilon_F=Σ h_v (∏_ancestors(1+1/p)−1)`.

For an ascending path the exact minimal-label product is `(v+1)/(v−1+2^(−k))`, which is strictly below `(v+1)/(v−1)`. The selected-child path partition covers every vertex once and starts at distinct actual leaves. The charge inequality `h≤2^h−1` gives the exact telescoping weight. The pure leaf sum is bounded by `19/6`; the charged leaf sum by `15/16`; multiplying by two gives `197/24`. Empty forests were separated from intermediate strict inequalities.

The monotonicity, decay `epsilon(z)≤(2/z)epsilon(2)`, curvature, and integral identities were checked from the true recursion. The proof of `X≥4,Y≥9` was independently checked against every allowed dyadic class of `e`, not just odd `e`. The derivative margin for the binary source is `−7/24` in its logarithmic normalization, hence `−7(2^a+1)/48` for the ordinary derivative.

The product of the two source lifts telescopes correctly. Replacing them by the monomial source polynomials away from the evaluation point would be invalid; the manuscript instead proves that the full difference has a simple factor `Z−2`. Its integral returns the original abundance and is explicitly not a degree bound.

## 2. Two-variable extension

The root investigator derived the five-variable analogue and the Jacobian; a separate investigation checked every step in `REVIEW_TWO_VARIABLE.md`. The weight inequality `w≤(5^w−1)/4` gives the leaf cost `(w+1/4)/(leaf−1)`, whose full-grid sum is at most `65/96`, giving the excess bound `65/48`.

The direct factor 2 in the five source is fixed in the chosen lift. Thus the displayed Jacobian is exact. Its two negative diagonal entries have magnitudes below `Y` and `X`, whereas its positive off-diagonal entries are at least `X,Y`, giving a strictly negative determinant. The more precise rearrangement and the integral imply `det J(2,5)<−X log F(P)`.

The reviewer observed that upper-quadrant uniqueness of the joint point follows more directly for every exact E by multiplying all rows. The final manuscript incorporates that stronger elementary statement and does not credit it to the new derivative constants. The derivative bounds still give the additional quantitative Jacobian and slope results. No assertion compares degrees across different forests.

## 3. Polynomial arithmetic

The root investigator checked the following arguments directly, in addition to the two separate reviews in `REVIEW_ARITHMETIC_SOURCE.md` and `REVIEW_ARITHMETIC_SIGNATURE.md`.

- On `|U|≥1`, the actual specialization `H_p(U)=P_p(2,U)` has modulus at least one. Nonconstant integer factors therefore have absolute value greater than one at 5; the prime value proves primitiveness and irreducibility when `W_p>0`.
- The highest-U coefficient is nonzero at `Z=2`, preventing degree loss in any positive-U-degree factor. All remaining Z-only factors specialize to units at 2 and, by the strict `rho<3/2` disk, are powers of `Z−1`. The multiplicity removed is the bivariate `kappa`, not the specialized `k`.
- Resultant exponents use the parent's full original Z-degree, since the parent equals −1 at every child root. Removing `Z−1` accounts for the `G_q(1)` factor. In two variables, a parent with positive `kappa` forces every child's value at 1 to be an integer unit, giving the exact monomial resultant.
- Both fixed-source norm bounds retain their degree and leading-coefficient costs. Two independent upper bounds are displayed separately; no unjustified ordering between them is used.
- The artificial completion has constant −1 because its binary remainder is odd and nonzero. The disk inequality is positive already at 7/5, including degree two. It preserves only the stated summaries and can fail the directly charged root signature.

Two presentation issues were corrected during review: a preliminary chained display incorrectly suggested an ordering between separate norm bounds; the final display separates them. Also the numerical value of `F_109(1)` is **−6**, not −11. The polynomial formula was correct throughout. The artificial `Q_109(1)=0` remains a valid demonstration of lost row structure.

## 4. Signatures and actual counterexamples

The root investigator checked the exact first and second derivative recurrences and the double-zero construction. For

`A=5^w Z^t(Z^r−1)(Z^s−1)−1`, `B=Z^u(Z^m−1)−1`, `F=Z^m A B−1`,

the second derivative at 1 is `−2(5^w r s+m(m+u))`, hence its multiplicity is exactly two. All numerical witnesses are complete true-prime local trees, with disjoint child closures.

The root independently supplied 19051, then the three-free witness 14045431. The latter's core excess is `−18477374/14045431<−1`, so the potential degree-independent lower bound `epsilon_G≥−1` is actually false even in a three-free pure tree. The total number of possible zero-valued vertices is distinguished from the sum of their multiplicities; neither bound controls the unbounded leaf count or degree.

The cyclotomic classification uses the established primitive irreducibility of the specialized core. Positive total five-charge prevents it from being monic; a pure internal tree has a positive real root greater than one; a pure leaf is `Z^h−1` with prime `h`. This covers every case and gives the source resultant's nonvanishing except for the explicitly isolated root 3. A separate review is `REVIEW_SIGNATURES.md`.

## 5. What the executable controls establish

`signature_probe.py` is a finite test of possible intermediate claims on genuine local trees with root at most 200000. It retains 2663 trees, including the two multiplicity-two examples in that range. It does not scan H2 exponent pairs.

`verify_source_lift.py` compares polynomial-coefficient derivatives with row derivatives and 13339 ancestor paths. Its exact leaf and curvature checks, plus the decay controls, check the implementation against the universal formulas.

`verify_two_variables.py` separately builds bivariate coefficients, checks both degrees and all positive-five-degree specializations, compares U derivatives, and distinguishes `kappa` from `k`. The 20023 example is reproduced exactly.

`verify_signatures.py` verifies five fixed witness trees and 19 distinct prime labels by trial division through their square roots. Its controls include both signs of the second logarithmic derivative at 1, the specialized multiplicity change, and the core-excess counterexample.

Both source-lift scripts also check Wall's known exact E with `(a,e)=(18,4)` and the correct full source factors. The four checks use exact integers and rational numbers. Their successful output does not prove the all-size statements or extend the known control into H2.

## 6. Formal and global status

No Lean or Lake executable is available in the local environment. No new Lean run, namespace audit, or official submission was made. The mathematical proof review does not stand in for kernel checking. The unchanged target still asks for a single upper bound on `a` over all its solutions. No bound on the moving degrees, total charge, root count, or general support has been proved here. All reports consistently retain that unresolved conclusion.
