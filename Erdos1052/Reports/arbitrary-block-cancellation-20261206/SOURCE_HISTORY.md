# Source equality, two-source coupling, and the remaining forcing gap

Audit date: 2026-12-06 JST. Reference main: `0278529680b8d3d7e14a8ff8c53a6eaccf0894f3`.

This is a targeted historical and mathematical audit for the next Erdős 1052 continuation. It does not solve H2, establish literature priority, re-run all prior programs, or certify the whole archive. The present read scope is recorded in §8. Repository publication is left to the main researcher.

## 1. Definitions that cannot be dropped

The necessary exact balance is

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p, \tag{E}
\]

where \(a,e\ge1\) and \(P\) consists of distinct ordinary primes outside \(\{2,5\}\). Ordinary prime supply is unique, and ordinary children are smaller than their parent. Thus there are two disjoint complete source forests \(D_2,D_5\).

The actual H2 leaf has additional hypotheses. In particular, its condition on odd \(e\) is an implication, `Odd e → e % 6 = 1`; **even \(e\) remains part of H2**. Results restricted to odd \(e\), or to a dyadic class of \(e\), are not global H2 results. Known examples used below have \(e<41\), so they are controls for (E), not H2 witnesses.

Write

\[
X=v_5(2^a+1)+\sum_{D_2}v_5(p+1),\qquad
Y=\sum_{D_5}v_2(p+1)=\lfloor X\log_2 5\rfloor.
\]

Then

\[
2^Y<5^X<2^{Y+1},\quad H_2=a-Y,\quad H_5=e-X,
\]

and the two normalized source products are

\[
(1+2^{-a})F(D_2)=\frac{5^X}{2^Y},\qquad
(1+5^{-e})F(D_5)=\frac{2^{Y+1}}{5^X}.
\]

For a source \(\beta\in\{2,5\}\), let \(\gamma=7-\beta\), \(n=a\) or \(e\), \(Q=\beta^n+1\), and \(c=v_\gamma(Q)\). If \(R_0\) is the product of its **actual** ordinary source roots, the indispensable equality is

\[
\gamma^cR_0=Q. \tag{1}
\]

For an ancestor-closed cut \(A\), remaining forest \(I\), remaining own/cross charges \(h,w\), remaining root product \(R\), and fixed source parameters

\[
d=n-H(D),\qquad k=c+W(D),\qquad t=\gamma^k-\beta^d,
\]

put

\[
V=\beta^h\gamma^w,\quad \Delta=V-R,\quad
u=\gamma^{k-w}R-\beta^{d+h},\quad g=\gcd(u,\Delta).
\]

The exact identities give

\[
u+\gamma^{k-w}\Delta=\beta^ht,\qquad
g=\gcd(t,\Delta)\mid t. \tag{2}
\]

Equation (1) says precisely that **the empty cut has \(u=1\)**. Models that specify positive \(u\), valid prime trees, the correct \(t_2,t_5\), and even their sum and coprimality, but omit this initial condition, do not impose the true source equalities. The fully consumed cut always has \((\Delta,u,g)=(0,t,t)\); it is an endpoint, not automatically a member of a usable family of several disjoint nonempty blocks.

## 2. Strong existing results using source arithmetic

### 2.1 Complete prefixes already have finite next-event bounds

The original ledger's M18–M20, around its lines 585–604, do not assume bounds on leaves or non-doubling vertices. A complete low prefix can be extended by pure multiplier-2 paths only for explicitly bounded lengths. Combining this finite extension set with a discrete abundance gap and the uniform tail gives an effective finite interval containing another critical vertex whenever an exponent is large.

The distinction is essential: **every finite prefix has a next-event bound; termination of repeated extension is not proved**. A divergent actual sequence has, after diagonal extraction, an infinite limiting support with infinitely many critical vertices. Reproving finite resolution does not eliminate that limit.

The source-count result at ledger line 690 is also already source-specific: a bound on the number of **all vertices** \(N_2\) alone bounds \(a\), and a bound on \(N_5\) alone bounds \(e\), by rational Matveev estimates. These are not bounds from source-root count or leaf count alone.

### 2.2 Fixed \(X\): the five side is already finite

The [charged-prefix primary report](https://github.com/miracleyacchi-lab/open-math-research/blob/0278529680b8d3d7e14a8ff8c53a6eaccf0894f3/Erdos1052/Research/2026-12-02/Recovered/charged_prefix/README.md), blob `139bed4737fd5a7913f190cd3b77bc71144889f7`, proves for both parities, with \(m_5\) the number of positive five-charge vertices of \(D_5\),

\[
e\le 2^{m_5}X+(2^{m_5}-1)\lfloor\log_5Y\rfloor
\le 5^X\bigl(X+\lfloor\log_5(3X)\rfloor\bigr). \tag{3}
\]

The argument uses increasing descendant-closed prefixes, an integer numerator gap, and the exact source correction \(1+5^{-e}\). It needs no fixed number of roots or leaves. Consequently bounded \(X\) makes \(e\) and the actual five source finite. In a hypothetical bounded-\(X\), unbounded-\(a\) sequence, one can pass to a subsequence with \(X,Y,e,D_5\) fixed.

Any new bounded-\(X\) argument should therefore attack the binary escape, not re-establish five-side finiteness.

### 2.3 The weak-budget criterion is an exact equivalence

The previously read [pseudoforest balance proof](https://github.com/miracleyacchi-lab/open-math-research/blob/0278529680b8d3d7e14a8ff8c53a6eaccf0894f3/Erdos1052/Reports/global-budget-20261204/PSEUDOFOREST_BALANCE.md) starts from the canonical complete ordinary closure of the two actual sources for arbitrary \(a,e\). Each distinct ordinary prime is expanded once, even when the incoming supply collides.

For total source-plus-row valuations \(B_2,B_5\), the simultaneous weak conditions

\[
B_2\ge a+1,\qquad B_5\ge e
\]

are equivalent to the exact balance, with no collisions. Thus the sought global contradiction can be stated concretely: show that all sufficiently large admissible pairs have at least one insufficient budget. Existing lower bounds on charge, residuals, child products, or source complexity do not by themselves prove this shortage.

The [exponent-one endpoint](https://github.com/miracleyacchi-lab/open-math-research/blob/0278529680b8d3d7e14a8ff8c53a6eaccf0894f3/Erdos1052/Reports/global-budget-20261204/ONE_SOURCE.md), read in full in this audit, concerns \(e=1\) and therefore does not close H2's \(e\ge41\) branch.

### 2.4 Actual divisor cores have a joint reconstruction theorem

The [joint uncoloured core proof](https://github.com/miracleyacchi-lab/open-math-research/blob/0278529680b8d3d7e14a8ff8c53a6eaccf0894f3/Erdos1052/Reports/joint-uncoloured-core-20261206/PROOF.md), blob `88de6c29a73a5d4a4c954007ccd0268c449a20da`, already uses both full source equations simultaneously.

Choose \(g,h\ge1\) with \(a/g,e/h\) positive odd integers. Let \(C\) be the intrinsic closure of the two subsources, and \(I\supseteq C\) a downward-closed set. Put \(U=P\setminus I\), \(J=R_I/R_C\), \(c_g=v_5(2^g+1)\), and

\[
2^{H(I)-g}5^{W(I)+c_g-h}=A/B
\]

in reduced form. For

\[
q=\frac{(1+2^{-a})(1+5^{-e})}{(1+2^{-g})(1+5^{-h})},
\]

one has \(J=(A/B)qF(U)\). The integer gap proves

\[
A\max\{1-q,F(U)-1\}<1
\quad\Longrightarrow\quad A=B=J=1,
\]

and the smaller core is an exact unitary perfect number. In particular, \(H(I)\le g\) and \(W(I)+c_g\le h\) force reconstruction. The contrapositive for every nonexact core is

\[
A\max\{1-q,F(U)-1\}\ge1. \tag{4}
\]

This is a genuine source bridge, but no theorem guarantees large common divisor cores or a bound on the positive residual \(A\). The separate H2-preservation report is also essential: a reconstructed host remains in H2 only under its stated exponent conditions, including the lower bound on the retained five exponent. Existence of a proper qualifying core is not established.

### 2.5 Low leaves already determine actual source order hulls

The [low-leaf order-hull proof](https://github.com/miracleyacchi-lab/open-math-research/blob/0278529680b8d3d7e14a8ff8c53a6eaccf0894f3/Erdos1052/Reports/low-leaf-order-hull-20261206/PROOF.md), blob `49a21298152e46df46599c2c61aff25384e79395`, is particularly close to the desired source forcing.

For explicit \(R=O(\log^2(X+2))\), let \(M=2^{4R}\). Select the actual source roots whose complete trees have a genuine leaf at most \(M\), and take the least common multiple of their exact source order indices. For large exponents, this hull equals \(e\) on the five side. On the binary side it equals \(a\), except for the classified single pure prime-power extension \(a=qg\le g^2/b\), where \(b\) is the common dyadic part. A proper reduction in this exceptional high-dyadic case preserves H2.

Thus at bounded \(X\), the selected leaf set is finite, and unbounded \(a\) requires a fixed low leaf with unbounded true ancestor order. **A bound on that ancestor order is still missing.** This report does not assert that every charged component contains a low leaf.

### 2.6 Bounded descriptions already bound an individual source exponent

The [periodic-path primary proof](https://github.com/miracleyacchi-lab/open-math-research/blob/0278529680b8d3d7e14a8ff8c53a6eaccf0894f3/Erdos1052/Reports/periodic-path-compression-20261206/PROOF.md), blob `f145b947b0d75a7401cca39a96cb78b642d74e69`, combines the true source equation with signed \(\{2,5\}\)-unit expansions and ESS. Bounded periodic description cost forces bounded source deficit, hence bounded \(X\), and an event-gap argument then bounds that source's own exponent.

The later nested-power-grammar ledger entry strengthens this to nested word powers. Bounded binary description cost bounds \(a,X,e\); bounded five description cost alone bounds \(e,X\), not \(a\). ESS finiteness of minimal unit equations is used correctly as finiteness, not as an already evaluated explicit height bound. Neither report supplies a uniform bound on the description cost.

### 2.7 Further fixed-transfer escape restrictions are already known

The reviewed ledger entries establish the following without eliminating arbitrary families:

| Actual-family hypothesis | Existing conclusion | Escape left open |
|---|---|---|
| Fixed \(X\), nested supports, every consecutive exponent ratio at most 2 | At most three strict steps | Incomparable supports or large jumps |
| Fixed \(X\), an odd-multiple chain of actual binary source exponents | At most two exponents; at \(X\le K\), at most \(2K\) | Nondivisibility families |
| Every finite subfamily has an actual common upper host | Bounded-transfer divisor-cone cardinality bound | No such host is guaranteed |
| Bounded \(X\), bounded leaves, eventual consecutive ratio below \(7/3\) | No infinite nested family | Growing leaves or faster jumps |
| Bounded binary periodic/nested grammar cost | Absolute exponent bound | Diverging grammar cost |
| Fixed \(X\), bounded maximal-path cofactor in the top primitive packet | Exponent bound by the cyclotomic-core theorem | Diverging cofactor |

These entries are `close-inclusion-20261205`, `divisibility-transfer-20261205`, `low-transfer-cone-20261205`, `multi-root-slack-20261206`, `nested-power-grammar-20261206`, and `cyclotomic-core-ceilings-20261206`. Their restrictions must not be silently generalized to all H2 supports.

## 3. Established obstructions to attractive but insufficient routes

1. **Finite source congruences do not force bounded exponents.** The ledger's finite-modulus construction makes both exponents arbitrarily large while matching any fixed list of small-source valuations and exponent-only congruences. It imposes neither full descendant closure nor both budgets.
2. **Direct cross-source disjointness is weak.** The [CROSS_SOURCE primary report](https://github.com/miracleyacchi-lab/open-math-research/blob/0278529680b8d3d7e14a8ff8c53a6eaccf0894f3/Erdos1052/Reports/global-budget-20261204/CROSS_SOURCE.md), blob `a9d26c19360f818b1601059dda1c3752da608ff5`, shows that a fixed odd-\(e\) binary forest blocks only a controlled finite number of odd prime trial exponents by direct overlap. Descendants and budgets remain necessary. Its hypotheses are odd-\(e\), not global H2.
3. **Source-only child-product bounds mostly force growth.** Existing results such as \(e<M_5\) in the covered even branches, or near-quadratic lower bounds for the binary child product in odd-\(e\) branches, do not supply the needed upper bound on \(M_2,M_5\).
4. **Irrational individual ray limits can multiply to a rational target.** The charged-prefix report gives an explicit composite-label two-ray countermodel. Primality and actual source equality must still be used.
5. **Even exact integer source equations alone are insufficient after primality is relaxed.** The earlier exact-integer-padding construction has infinitely many exact relaxed source balances. It has composite/noncoprime labels and violates H2's dyadic restriction, so it is not an H2 counterexample.
6. **Residual cancellation factors need not consume an ordinary supplier.** In actual \(E(18,4)\), the cut with remaining binary forest \(\{7,19,37\}\) has \(g=61\), while 61 is absent from the ordinary prime set and all source/row factors.
7. **Low-height blocks need an existence theorem.** Bounds showing that cancellation is small usually make reduced heights larger. A bound on the fraction of large \(g\)'s cannot be read as a theorem that some required disjoint blocks have small reduced height.

## 4. What simultaneous cancellation gives rigorously

These are elementary consequences or clearly labelled combinations of established lemmas, not claims of new literature priority.

### 4.1 Coprime terminal resources

For the two sources,

\[
t_2=5^X-2^Y,\qquad t_5=2^{Y+1}-5^X,
\]

so

\[
t_2+t_5=2^Y,\qquad \gcd(t_2,t_5)=1,\qquad \gcd(t_2t_5,10)=1. \tag{5}
\]

Every binary cancellation divisor is coprime to every five-side cancellation divisor, including divisors at different cuts. This prevents reuse of the same prime-power resource across colors. It does not identify those primes with ordinary forest vertices.

For \(B\ge2\), put \(\Lambda_B=\operatorname{lcm}(1,\ldots,B)\). Then

\[
\gcd(t_2,\Lambda_B)\gcd(t_5,\Lambda_B)
=\gcd(t_2t_5,\Lambda_B)\mid\Lambda_B. \tag{6}
\]

The right resource is \(\Lambda_B\), not its square. Also \(t_2t_5\ge2^Y-1\), because two positive integers of sum \(2^Y\) have product at least \(2^Y-1\). Thus the terminal logarithmic mass above this truncation is at least

\[
\log(2^Y-1)-\log\Lambda_B.
\]

This is a statement about terminal factorization; it does not force high-level cancellation at a nonterminal cut.

### 4.2 A joint mean bound needs the correct cube hypothesis

On each **one-step available-root cube**, the established adjacent-state lemma makes the density of cancellation at any fixed prime-power level at most one half. Applying it to (6) gives

\[
\operatorname{GM}_{A_2}\gcd(g_2(A_2),\Lambda_B)
\cdot\operatorname{GM}_{A_5}\gcd(g_5(A_5),\Lambda_B)
\le \sqrt{\gcd(t_2t_5,\Lambda_B)}\le\sqrt{\Lambda_B}. \tag{7}
\]

Both cubes must have a positive one-step dimension. Equation (7) does **not** automatically extend to arbitrary-depth blocks: their adjacent difference need not be 1. Section 5 gives an actual (E) counterexample to that extension.

For general independent choices of cuts, geometric means of the product factor into their two marginal means. Coprimality alone adds no lower bound on either marginal cancellation. Likewise the identity

\[
g_2q_2+g_5q_5=2^Y,\qquad q_i=t_i/g_i,
\]

is exact, but bounding none of its four positive factors does not yield a height or depth upper bound.

### 4.3 At least one normalized terminal gap is substantial

Set \(T=5^X/2^Y\in(1,2)\). Then

\[
\frac{t_2}{5^X}=1-\frac1T,\qquad
\frac{t_5}{2^{Y+1}}=1-\frac T2.
\]

The first expression increases and the second decreases. They meet at \(T=\sqrt2\), so

\[
\max\left\{\frac{t_2}{5^X},\frac{t_5}{2^{Y+1}}\right\}
\ge1-\frac1{\sqrt2}. \tag{8}
\]

This is uniform and uses no parity assumption. Its scale is transfer, not the full source exponents: \(5^X\) can be tiny compared with \(2^a\) or \(5^e\). It therefore does not guarantee the large-source-relative \(t\) regime required by some earlier estimates, nor a nonterminal large \(g\).

## 5. Exact controls that delimit new block claims

### 5.1 Source equality need not force nonterminal \(g>1\)

For the known exact balance \((a,e,P)=(6,1,\{3,7,13\})\), \(n=87360\), one has \(X=1,Y=2\), and \(D_5=\{3\}\). The five-side terminal parameter is \(t_5=3\).

Its two cuts have cancellation values 1 at the empty cut and 3 at the terminal cut. The empty-cut residual is exactly \(u=1\), so true source equality is imposed. Thus a completely unqualified local claim that source equality forces a nonterminal cancellation greater than 1 is false. This small control does not refute an asymptotic statement restricted to H2 or growing \(t\).

### 5.2 Arbitrary-block prime-power density can equal 1

For the known exact balance

\[
a=18,\quad e=4,\quad
P=\{3,7,11,13,19,37,79,109,157,313\},
\]

the binary forest is \(D_2=\{3,7,11,13,19,37,109\}\), with \(X=3,Y=6,t_2=61\). Choose the ancestor cut

\[
A_0=\{3,11,13,109\},\qquad I=\{7,19,37\}.
\]

The remaining source roots are 7 and 37, and \(37\to19\). The exact quantities are

\[
R=259,\quad V=320,\quad\Delta=61,\quad u=2379=61\cdot39,
\quad g(A_0)=61.
\]

Take the one arbitrary-depth block \(B_1=I\). Adding it reaches the terminal cut, also with \(g=61\). Hence level 61 occupies both points of this one-dimensional block cube: its density is 1. The block abundance is \(320/259\), and its numerator difference is 61. Therefore the general bound \(\gcd(g_0,g_1)\le61<259\) remains valid, while one-step adjacent coprimality does not.

## 6. Difference from the current cancellation reports

The newly concurrent [weighted-chain cancellation proof](https://github.com/miracleyacchi-lab/open-math-research/blob/0278529680b8d3d7e14a8ff8c53a6eaccf0894f3/Erdos1052/Reports/weighted-chain-cancellation-20261206/PROOF.md), blob `b6faa04eae8e79944efd56bed915cfee4950f539`, already treats disjoint ancestor-admissible blocks of arbitrary depth. Its basic pair estimate is for **comparable** states \(S\subsetneq S'\). It obtains a bound on high states along chains, then a Lubell bound, a mean bound, and conditioning on a cheap subcube. It explicitly leaves favorable block existence open.

The root researcher's proposed extension of weighted-cancellation-codes to **all distinct pairs** in an arbitrary-depth block cube is not stated in this chain report. For differing block sets \(U,Z\), their abundance fractions satisfy \(1\le F_U,F_Z<2\). The largest differing ordinary prime shows \(F_U\ne F_Z\). If their reduced denominators are \(t_U,t_Z\), then

\[
0<|s_Ut_Z-s_Zt_U|<t_Ut_Z.
\]

The common cancellation divisor divides this difference by the two cut congruences. Thus the old all-pair weighted-code argument carries over as proved in PROOF.md with these block denominators. The one-step special saving from adjacent difference 1 is lost, as §5.2 demonstrates. This is a distinction in domain and combinatorial strength; it still does not force favorable blocks from a source equation.

The earlier private-coordinate report does cover arbitrary blocks, but its packing conclusion requires a protected modulus and quantitative upper costs. If the blocks consume the whole initial frontier, the reverse protected modulus is 1; the forward remaining protection is only the smooth source factor, bounded at fixed \(X\). The new cancellation upper bounds do not supply the missing upper cost or a retained large ordinary protected factor.

## 7. Remaining proof obligations

The present audit did not find a derivation of mandatory nonterminal large cancellation, favorable disjoint low-height blocks, or a uniform arbitrary-depth upper bound from (1) and (5).

At bounded \(X\), the strongest existing statements reduce a divergent sequence to a fixed five source and a binary family with an unbounded low-leaf ancestor order, divergent structural description, and unbounded relevant path cofactors. Nested or divisibility subfamilies face additional restrictions, but incomparable supports are not eliminated.

At unbounded \(X\), both sources must become structurally more complex under the existing conditional bounds. The coupling does not currently forbid that simultaneous growth. To close either regime, one needs a theorem that uses genuine prime source factors and their complete descendants to bound a residual resource, force a suitable subsource reconstruction, or prove one canonical supply budget is insufficient. Merely showing that most cuts have little cancellation gives a lower-height-direction obstruction to small blocks, not the required upper bound on their cost.

## 8. Read and execution scope

Earlier sessions read all of the initial ledger's first 1,700 lines and selected primary proofs; separate audit files retain that history. This turn reread targeted ledger ranges for complete prefixes, source count, finite source-congruence obstructions, close inclusion, divisibility transfer, divisor cones, leaf attribution, common-core reconstruction, low-leaf hulls, description compression, and cyclotomic path cofactors. The latest ledger tail at reference main was fetched; the current chain-cancellation addition was treated as existing work.

Seven primary files were fetched at the fixed reference main and read fully this turn:

| File | Git blob |
|---|---|
| `joint-uncoloured-core-20261206/PROOF.md` | `88de6c29a73a5d4a4c954007ccd0268c449a20da` |
| `low-leaf-order-hull-20261206/PROOF.md` | `49a21298152e46df46599c2c61aff25384e79395` |
| `weighted-chain-cancellation-20261206/PROOF.md` | `b6faa04eae8e79944efd56bed915cfee4950f539` |
| `global-budget-20261204/ONE_SOURCE.md` | `2e79f9b5a8ef52f592fc242ba9c4ed768077882e` |
| `global-budget-20261204/CROSS_SOURCE.md` | `a9d26c19360f818b1601059dda1c3752da608ff5` |
| `Recovered/charged_prefix/README.md` | `139bed4737fd5a7913f190cd3b77bc71144889f7` |
| `periodic-path-compression-20261206/PROOF.md` | `f145b947b0d75a7401cca39a96cb78b642d74e69` |

The archive's original Matveev/ESS papers were not re-proved or newly audited in this turn. The current H2 file was not re-fetched here; its pinned type and parity interpretation were inherited from the previous audit and independently checked by the read primary reports. No Lean build was run. No prior finite-check count was presented as new verification.

The accompanying `source_check.py` is a new standard-library exact check of the three known (E) controls, every ancestor cut in their source forests, all cut-pair numerator inequalities in those controls, the two explicit obstruction examples, and finite transfer/truncation identities. Its JSON states that these are outside H2 and not a proof by testing.
