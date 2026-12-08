# Independent final scope and proof review

Date: 2026-12-08 JST. Reviewer: global_source_structure.

**Verdict: PASS as a paper-level proof, with the stated external analytic dependency and limitations.** This is not Lean/kernel verification or official acceptance. Literal H2 remains open.

## Exact reviewed version

- PROOF.md SHA-256: `e17e95b25f0bc442267b3496de325e43b381de48eddbe279828a2f781329ae23`.
- TARGET_H2.txt Git blob: `b9ea54b770ec502f2dc5884bfa3e4178546b9985`.
- Both hashes were independently computed from the final local bytes after the protected lower-left grid paragraph was added.
- The source H2 declaration retains both e parities, e>=41, all congruence/divisibility filters, and its absolute a-bound conclusion.

This reviewer read the complete final PROOF.md, the preceding deficient-cut and arbitrary-packet papers, the entire older CONCENTRATION.md (blob 764d04eaa631525f2b079f34256546afcad28943), and targeted historical ledger entries. This is not an independent reproof of every archived theorem or an exhaustive priority search.

## 1. Analytic reduction and its boundary

The displayed local-form product in Section 1 is correct for primitive z=(L,1,x,...,x^d): the powers of x at the real and beta-adic places cancel, leaving ((L-Q(x))/L)T. The forms are independent at each place. A recurring proper linear subspace must have nonzero L coefficient, since a nonzero fixed polynomial cannot vanish at infinitely many distinct x. The beta-adic lowest-term valuation and the separate fixed-polynomial gamma-adic o(g) argument give the claimed exact leading truncation.

The clarification that t<=d on an infinite sequence of nonempty complements is sufficient to justify j>=1. For t>d, every label is eventually below x^t. Constants may depend on the fixed polynomial and scale. No uniformity for a changing polynomial degree is asserted.

This checks the use and normalization of the stated p-adic Subspace Theorem; it is not a new formal proof of that external theorem.

## 2. Protected companion and general alternating criterion

For a nonconstant common polynomial factor G of a truncation and the actual companion, Gauss's lemma gives a monic integral divisor. Since G divides X^K+1, its constant term is +/-1. Its beta-adic valuation at beta^g is zero and its gamma-adic valuation is o(g), so its prime-to-10 part grows exponentially and supplies an ordinary prime. That prime would belong both to the companion source and the selected forest boundary, contradicting valuation-one ordinary supply.

This argument correctly uses disjoint complete source closures, not merely coprime source integers.

Section 2A is valid: an alternating monic divisor A of Y^K-1 with nonzero coefficients +1,-1,...,+1 has A(1)=1. With odd K, its roots pair into nonreal conjugate pairs, so its degree is even. Thus Q=A(-X) is monic and divides X^K+1, while Q(-1)=1 forces X+1 into the companion. Every upper coefficient sum is0 or1. If it is1, the truncation is odd at5^g; if0, it is divisible by X+1. These exhaust the possibilities. The condition that A actually divide a fixed squarefree polynomial Y^K-1 is explicitly retained.

## 3. Coprime odd two-generator factors

The semigroup coefficient lemma is proved for arbitrary coprime odd u,v>1, including composite values. Integrality follows from polynomial lcm divisibility. Below uv, a representation iu+jv=n is unique when it exists, and coefficient differences r(n)-r(n-1) give the alternating pattern. Its degree is less than uv, so the proof covers every coefficient.

The parity/protection alternative is exhaustive for all leading truncations. At x=5^g, the companion x+1 has ordinary part (x+1)/2>1. A truncation divisible by x+1 forces this ordinary part into T; actual source-closure disjointness excludes it. The exact companion obstruction does not itself require a limiting argument; only reduction to exact truncations is ineffective and asymptotic.

The primitive substitutions Phi_(2d)(X)=Phi_(2rad(d))(X^(d/rad(d))) are used correctly. For d with at most two distinct odd primes, the necessary companion divides the corresponding local source and hence the actual host source with odd quotient.

## 4. Arbitrary fixed-K grid

For K=UV with gcd(U,V)=1 and fixed divisor chains, every interior cell is the protected two-generator polynomial D_(u_i,v_j) at the substitution exponent U_(i-1)V_(j-1). Coprimality across axes is sufficient; no coprimality among steps on the same axis is needed.

The added lower-left rectangle paragraph correctly preserves protection under substitution. The lower-left rectangle product equals F_(U_(i-1)V_(j-1)), and its value is Y+1 for the substituted Y. It divides the local F_(U_i V_j) and is disjoint from the cell's complete ordinary forest. Y is1 modulo4 and at least5, so Y+1 has 2-adic valuation1 and a nontrivial ordinary part. The argument does not silently assume that this protecting product is a single grid factor.

The telescoping identity (G1) and degree identity deg B_ij=(U_i-U_(i-1))(V_j-V_(j-1)) are correct, including axes with index0. Empty axes recover the one-dimensional chain. The total degree is K and the number of cells is finite for fixed K.

The common cutoff scaling is correct: each substitution exponent multiplies both its local polynomial degree and its logarithmic scale. Consequently the cell contributes min(t,A_i C_j/K) to the host-normalized lower bound. Ordinary forests are disjoint, so the cell bounds are genuinely summable. Total combined charge is1+o(1) after normalization.

## 5. Chain optimization and improvement

Splitting an axis step ab into a then b replaces one positive degree weight by two positive weights of equal total, so its clipped sum cannot decrease. For adjacent a<=b, swapping them makes the two weights more balanced: (a-1,a(b-1)) becomes (b-1,b(a-1)). Both entries remain between the old minimum and maximum, with unchanged total. Thus descending prime steps maximize each axis envelope, and tensoring preserves this domination.

The grid refines either corresponding concatenated chain. When both axes are nonempty, the strict-improvement interval in (G4) is valid: the largest b_j occurs at the final V step, since earlier increments are at most1/3 of V whereas the last is at least2/3. The piecewise formula (G5) is the exact clipped-sum difference for splitting one weight into two.

For arbitrary fixed odd K with at least two distinct primes, choosing the axes by a cut between distinct prime sizes reproduces the optimal descending one-dimensional chain in the concatenated order. This establishes the claimed improvement over that chain without claiming a complete primitive partition for three or more primes.

## 6. Finite maximization and finite menus

Section 8A has correct quantifiers. There are finitely many coprime splits for fixed K because an entire prime power must lie on one axis. Different grids are alternative decompositions of the same forest; their lower bounds are maximized, not added. A finite pointwise maximum of valid bounds remains valid. No claim that this maximum is concave or that one split is optimal for every t is made.

For fixed B,t,epsilon, there are finitely many odd K<=B and finitely many optimized grid systems. Taking the maximum of the individual thresholds, after converting e=Kg, gives one threshold E0(B,t,epsilon). The maximum over divisors K|e can therefore depend on the particular exponent e. K=1 ensures the menu is nonempty. This does not authorize B=e or unbounded moving polynomial degree; that restriction is stated explicitly.

## 7. Retained limitations and attribution

- All new source statements concern combined row charge, not five valuation alone.
- The coefficient alternation is classical and attributed; it is not counted as a newly discovered fact.
- The earlier exact five-own-charge inequalities and mixed concentration results are retained. STRUCTURE.md distinguishes the derived combined-rank consequences and binary scope extension from rediscovery of the older row principle.
- The three-prime truncation example is an obstruction to this proof method, not an actual forest or an H2 counterexample.
- The grid bounds do not force a fixed divisor pattern, do not solve a->infinity with bounded e, and do not rule out distributed or subexponential-scale charge profiles.
- No absolute bound on a,e,X, depth, width, root count or forest complexity has been established.
- No new Lean proof, kernel check, axiom audit or official submission is claimed.

No blocking mathematical or quantifier error was found in the frozen manuscript.

## Independent finite controls

The separate standard-library coefficient checker reviewed 91 coprime odd pairs, 24023 coefficients, 91 four-factor identities, and 9894 truncations (4947 parity cases and 4947 protected cases), with 19788 integer evaluations, 12 prime-power substitutions and 36 degree partitions. Its two recorded runs were byte-identical; output SHA-256 e3ed4710436d196b4e84c8a4d38b350b839f1b55f7dee790e884c7488126d14c. These are algebraic regression checks and do not prove the analytic theorem. The present scope review of the general grid and finite-menu quantifiers is mathematical, not an extrapolation from those finite counts.
