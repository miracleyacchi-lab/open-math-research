# Bounded-X completion audit: the remaining binary escape

**Date:** 2026-12-07 JST.  
**Reviewer:** `/root/literature_audit`.  
**Current reference main:** `ec566b34c935bbeb849c31239d39ec2ebd814e8f`.  
**Reference ledger:** `50fb6310d79bb45d52343f191b468270f1f96022`.  
**Conclusion: OPEN. No proof of general bounded-X binary finiteness was obtained.** The original H2 and Erdős #1052 are not solved by this audit.

This is a focused integration and obstruction audit. It does not describe existing conditional bounds as a completed proof. The exact files read or reused are recorded in `completion_bounded_x_sources.json`; a small actual-arithmetic check is supplied separately. No GitHub write was performed by this reviewer.

## 1. Exact question and established reduction

The necessary exact equation is

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,
\]

where `a,e>=1` and `P` is a finite set of distinct primes outside `{2,5}`. H2 adds its archived conditions, including `e>=41`, `8∤e`, and an implication restricting e when e is odd. **Even e remains in scope.** Here `a=v_2(n)` and the dyadic exponent `k=v_2(a)` are different quantities.

Unique ordinary supply gives complete disjoint forests `D2,D5`. Put

\[
X=v_5(2^a+1)+\sum_{p\in D2}v_5(p+1),\qquad
Y=\sum_{p\in D5}v_2(p+1).
\]

Then

\[
Y=\lfloor\log_2(5^X)\rfloor,\quad
(1+2^{-a})F(D2)=T_X:=5^X/2^Y\in(1,2),
\]

\[
(1+5^{-e})F(D5)=2/T_X.
\]

The question assigned here is whether, for each fixed K, these genuine H2 configurations with `X<=K` have a uniform upper bound on a. This alone would still leave the separate task of controlling unbounded X for the original target.

The earlier charged-prefix bound

\[
e\le5^X\bigl(X+\lfloor\log_5(3X)\rfloor\bigr)
\]

and the finite intrinsic closure of `5^e+1` allow an unbounded hypothetical sequence to be restricted to fixed `X,e,Y,D5`. Hargrave's fixed-w theorem has the same **five-side** effect, with `w=X`; it does not prove binary-side finiteness. This audit re-read the earlier primary-source scope audit, not every external PDF or computed certificate again.

## 2. A stronger existing formulation of the missing bound

The primary report `Reports/charged-order-quadratic-20261205/PROOF.md`, blob `d1078203b3ba69b27e8f7e42204b5361d77cb6a5`, was fetched and read in full in this turn. Its assumptions include the relevant H2 restrictions. Write `a=b u`, `b=2^{v_2(a)}`, and define

\[
B=\max\Bigl(\{10\}\cup
\{\operatorname{ord}_p(2)/2:
p\text{ is a true binary source root whose tree has positive row five-charge}\}\Bigr).
\]

Its already-proved estimate is

\[
\boxed{a b\le B^2.} \tag{1}
\]

Consequently bounded-X completion would follow from a bound on these **charged true-source-root orders**. The number of such roots is at most X, because their complete trees are disjoint and each consumes at least one unit of row five-charge. A bound on their number is not a bound on their orders or labels.

This is not a newly discovered order-hull theorem. It is a precise existing reduction identifying the missing arithmetic input. The low-leaf order hull, path cofactor estimates, and dyadic valuation spectrum give additional necessary structure, but none supplies an upper bound on B in (1).

## 3. What the new zero-charge theorem adds at a stable source core

### 3.1 Elementary parameter extraction

The local charge budgets give a uniform bound on the number of odd prime factors of a, counted with multiplicity, when X is bounded. In the b=2 branch it is at most X; for b>=4 it is at most `2X-2`; the old odd-a divisor bound supplies the low branch. Thus a coarse uniform bound `Omega(u)<=2K` suffices here.

After a subsequence, either b is fixed or b tends to infinity. In the fixed-b case, write the odd parts in increasing prime order. There are only finitely many multiplicity patterns with bounded Omega. Extract a fixed pattern, then for each prime coordinate take a subsequence on which it is constant or tends to infinity. The constant coordinates define a fixed odd integer `u0`; the others escape. Hence

\[
a_j=g t_j,\qquad g=b u_0,
\]

where the odd tails have no fixed prime factor eventually. Greedy thinning makes the nontrivial tails pairwise coprime. This is a shorter route to a special part of the prior stable-source-core extraction, not a new exclusion of such tails.

For each fixed ordinary prime p, the condition `p|2^{a_j}+1` depends on the fixed integer `ord_p(2)/2`. Its eventual truth is exactly the condition that p divides `2^g+1`. The complete stable true-source core is therefore `C=C(2^g+1)`, as in the earlier theorem.

### 3.2 Rigorous zero-residual-charge closure

**Corollary of zero-charge quotient rigidity.** Let a family of ordinary-admissible binary sources have exponents `a=g t`, where g is fixed and t is odd. Suppose the total source charge is exactly the charge

\[
X_g=W(2^g+1)
\]

of the fixed subsource. Then the exponents in the family are bounded, without any assumption on leaves, branches, depth, or prime orders.

**Proof.** Factor additivity gives

\[
W\!\left(\frac{2^{gt}+1}{2^g+1}\right)=X-X_g=0.
\]

For t>1, the new local theorem allows only `t=3,5,7` at g=1, only t=3 at g=2, and at most one possible prime multiplier at each g>=3. In the last case `gt<=g^2/4`. Including t=1 still leaves a finite explicit set. In a full source, the three g=1 nontrivial cases additionally collide with its old leaf 3, but that refinement is unnecessary for boundedness. QED.

Thus a hypothetical infinite fixed-b, fixed-X family must satisfy

\[
\boxed{B_{\mathrm{res}}:=X-X_g\ge1.} \tag{2}
\]

This closes exactly the class in which **all** five-charge is contained in the stable true-source core. It does not close positive residual charge. It is a direct corollary of the just-published local theorem, not a new independent mechanism.

### 3.3 A crucial distinction

The statement “all charged vertex labels eventually stabilize” is weaker than “all charge belongs to the stable true-source core.” A fixed charged vertex may lie in a component whose actual source root moves. It may have infinitely many fixed ancestors, or a finite fixed ancestry followed by a parent escaping to infinity.

Therefore the earlier limit notation `kappa=0`—no charged labels escaping—does **not** imply `B_res=0` in (2). Applying the zero-charge theorem on that mistaken identification would be an invalid completion.

## 4. Exhaustive remaining charge/order alternatives

The old order estimate (1) gives a particularly clean necessary dichotomy. If `a_j` tends to infinity in a bounded-X H2 sequence, then `B_j` tends to infinity. Choose a charged source-root tree attaining an unbounded order and one positively charged vertex inside that tree. Since total charge is bounded, a subsequence has one of the following forms:

1. **A fixed charged ordinary vertex has true source ancestors of unbounded order.** Its intrinsic descendant subtree is fixed. Its actual parent chain need not stabilize up to a source root.
2. **Charged vertex labels themselves escape to infinity.** Their total five-charge stays bounded, but the real abundance contribution of each moving vertex may tend to one.

This follows by taking a constant or diverging subsequence of the chosen integer labels. A fixed true source root cannot account for unbounded order, so a fixed charged witness in the first case lies outside the stable true-source core.

This dichotomy is an elementary consequence of existing results. Neither alternative is excluded by the currently read proofs. In the fixed-core formulation, if there is no fixed charged residual vertex, all of the positive integer `B_res` escapes in moving charged rows. If some charge stabilizes outside the core, the first alternative occurs; additional charge can still escape simultaneously.

The dyadic valuation spectrum handles the high-`v_2(a)` branch by forcing depth or ordinary side products to grow. The affine/cofactor and grouped-path estimates force omitted own charge or side products to grow when a source order grows. These are **lower bounds on the resource an escape needs**. No current theorem bounds those resources above by X.

## 5. Limit forests: every unresolved shape is retained

The limit-forest primary audit and uniform tail theorem allow prime-membership diagonalization. In a hypothetical fixed-X divergent sequence,

\[
F(D_\infty)=T_X,
\]

and the limit support is infinite. A finite nonempty ordinary support cannot have the required abundance: its largest prime survives in the reduced denominator, whereas `T_X` has only a power of two there.

For a fixed limit vertex, the exact alternatives are:

| Alternative | What is actually known |
|---|---|
| In the stable source core | Entire finite component is fixed in each late source. |
| Infinite fixed ancestry | Component is rootless, with one end. |
| Finite ancestry outside the core | Its last fixed vertex acquires an ordinary parent tending to infinity in the finite hosts. |

Different limit components can merge at moving high ancestors in every finite host. A limit-component root need not be a true source root of those hosts.

There are two global leaf regimes:

- **Infinitely many limit leaves.** All but finitely many are pure Mersenne leaves. Bounded X does not bound their count.
- **Finitely many limit leaves.** There are finitely many branch vertices and components, and the high part consists of pure unary rays. Rational abundance excludes exactly one infinite ray, but leaves two or more infinite rays unresolved.

Finite actual leaf sets need not stabilize merely because the limit has finitely many leaves; extra leaves may escape. Likewise pointwise convergence does not yield a nested subsequence of exact supports. The transition-digit and weighted-monomial reports impose substantially more structure than this general limit provides.

## 6. Why the proposed analytic and ordering bridges do not complete the proof

### 6.1 Bounded Omega does not bound a prime multiplier

The family of odd primes already has Omega equal to one and is an infinite divisibility antichain. The existing finite-sieve theorem further shows that sufficiently large new prime multipliers avoid any fixed finite forbidden-divisor list that the baseline avoids. Congruences can be preserved by taking primes in `1 mod M`, using the already cited Dirichlet input.

This is a statement about parameters surviving specified necessary tests, not the existence of admissible sources or H2 solutions. It identifies why the new local charge bounds and any finite list of such exclusions do not themselves upper-bound a.

### 6.2 Local compactness does not create exact support inclusion

As a set-theoretic warning, the finite sets

\[
A_n=\{2,4,\ldots,2n\}\cup\{2n+1\}
\]

converge on every fixed finite prefix to the infinite set of positive even integers, but are pairwise incomparable by inclusion. This is not a prime-forest example; it refutes the proposed **compactness inference itself**. Genuine arithmetic would have to supply the missing inclusion property.

Consequently one cannot apply the transition-local run theorem or the nested-ray monomial theorem to arbitrary pointwise-convergent H2 supports. Their hypotheses of nested actual forests, eventually fixed branch data, and bounded leaves must be established separately.

### 6.3 Even very strong monomial irrationality permits the full rational product

For a positive transcendental real tau and a positive rational L, put

\[
\alpha_1=\tau,\qquad \alpha_2=L/\tau.
\]

Then `alpha1 alpha2=L` is rational. Every nonconstant integer exponent vector `(r,s)` gives

\[
\alpha_1^r\alpha_2^s=L^s\tau^{r-s},
\]

which is transcendental when `r!=s`: if a nonzero integer power of tau were algebraic, tau would be algebraic as well. Their reciprocals are rationally linearly independent, and even an affine rational relation between them would force tau to satisfy a nonzero quadratic polynomial.

This is an algebraic-profile countermodel, **not** a pair of prime chains or a counterexample to H2. It shows that strengthening the weighted-monomial conclusions to exclude every nonconstant monomial relation would still not contradict the **constant-vector** full-product relation. One needs an additional consequence of the endpoint dynamics or prime arithmetic.

Asynchronous heights are a separate issue. Bounds that require comparable endpoint heights, a favorable integer weight shift, or bounded incremental digit complexity cannot be applied without proving those properties. The existing weighted-monomial report explicitly supplies profiles outside its favorable-height regime.

### 6.4 Admissible sources are not closed under joins

There is a small exact source-only witness to another tempting bridge. Both binary sources with exponents 6 and 22 are individually ordinary-admissible:

\[
2^6+1=5\cdot13,\quad 13+1=2\cdot7,\quad7+1=8;
\]

\[
2^{22}+1=5\cdot397\cdot2113,
\]

\[
397+1=2\cdot199,\quad199+1=8\cdot25,
\quad2113+1=2\cdot7\cdot151,
\quad151+1=8\cdot19,
\quad19+1=4\cdot5.
\]

Their charges are 1 and 4. Both have the actual leaf 7. In the joined exponent 66, both 13 and 2113 are source factors; their rows both supply 7, so `2^66+1` is inadmissible.

These are real factorizations and complete local forests. No full E completion at exponent 22 is asserted. The example demonstrates that a contradiction in a joint source cannot simply be transferred to either of the separately admissible sources. The previous quotient-packing theorem carefully keeps this distinction.

## 7. Precisely what would finish bounded-X finiteness

The following are sufficient directions, not established conclusions:

1. A bound in terms of X on the charged true-source-root half-orders B in (1). This immediately bounds a, and has no unspoken leaf or nesting hypothesis.
2. A source-arithmetic argument excluding both charge/order alternatives in §4. Merely showing that one of them occurs is the existing reduction.
3. An exclusion of all infinite exact limit configurations at each fixed repeated part `5^e`, including infinitely many Mersenne additions and multiple rootless prime-ray components. Hargrave's compactness theorem gives the relevance of such an exclusion, not its truth.

An upper bound on labels of charged vertices alone would not finish item 1: a fixed charged descendant can have moving source ancestors. A bound on leaves alone would not finish item 3: the remaining multiple-ray rational-product case must also be settled. A proof restricted to nested supports would not cover an exponent or support antichain.

**No missing proposition above was proved in this turn.** The fixed-core zero-residual-charge case is rigorously closed, but the positive residual-charge classes remain open. Therefore no bound `A(K)` for all bounded-X H2 candidates is claimed.

## 8. Actual checks, provenance, and final status

`completion_bounded_x_check.py` uses only exact integer arithmetic and standard-library rational numbers. It checks:

- The three genuine known exact E controls `(a,e)=(2,1),(6,1),(18,4)`; all are explicitly outside H2 because `e<41`.
- Three actual subsource/quotient decompositions and exact charge differences, including the zero-charge extension `2 -> 6`.
- The two individually admissible binary sources and the concrete joined-source collision in §6.4.

Result: **PASS**. No artificial integer labels were checked as prime paths; the algebraic and set-theoretic examples in §6 are explicitly only countermodels to the indicated inference steps. There is no numerical evidence here of an H2 solution or of an infinite family.

Important primary references reused or read:

- `zero-charge-quotient-rigidity-20261207/PROOF.md`: all-baseline local pure quotient theorem and general charge budgets; reviewed in the preceding turn.
- `charged-order-quadratic-20261205/PROOF.md`, blob `d1078203b3ba69b27e8f7e42204b5361d77cb6a5`: fetched/read in full now and saved under `completion_bounded_x_sources/`.
- `stable-source-cores-20261205/PROOF.md`, blob `be7e7f6585e43989c027c27a02ad9328917d2ec1`: saved primary reread.
- `ancestor_history_limit_forest.md`: precise limit-component and escaping-supplier audit, with its immutable primary references.
- `weighted-monomial-relations-20261207/PROOF.md` and the saved transition-local binary-run proof: exact conditional hypotheses reread.
- `odd-source-obstructions-20261206/PROOF.md`, §6: existing finite-sieve and moving-root limitations, reconsulted.
- `ancestor_order_hargrave_audit.md`, especially §§4–5: archived primary-source verification of fixed-w five-side finiteness and the explicitly unresolved multiple-chain/infinite-Mersenne alternatives. No independent new Lean build was performed.

**Final status: bounded-X H2 finiteness OPEN; original H2 OPEN; Erdős #1052 OPEN.** This report records an exact stopping point, rather than presenting a list of necessary conditions as a solution.
