# Global-source proof attempt for Erdős #1052 / the exact assigned H2

2026-12-07 JST. **Result: no unconditional upper bound on the transfer X, the binary exponent a, or the forest complexity has been proved in this continuation.** This is an unsuccessful general proof attempt and a selection of the remaining arithmetic obligation. It is not a new finite-exclusion campaign, a completed H2 proof, or a claim that all literature has been exhausted.

## 1. Exact domain and read scope

The repository checkout used here is `adf323564c39540dd8f562672eed03f077ec2d03` of `miracleyacchi-lab/open-math-research`. The exact target was read from `Erdos1052/Reports/assigned-h2-proof-audit-20261207/TARGET_H2.txt`. It is

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.

It asks for a single absolute A bounding `padicValNat 2 n` for every n satisfying the full hypotheses. The five exponent is at least 41; the hypothesis is **Odd e implies e mod 6 = 1**, not Odd e. Both parities remain in scope. All of the original finite residue and divisibility filters are retained. I did not replace the domain by minimal representatives, a fixed number of primes, a fixed exponent, a bounded edit distance, or a nested sequence.

The following full original local proofs were read for this attempt:

- `Reports/h2-general-proof-audit-20261207/UNBOUNDED_X.md`, blob `e022045e87239879b89ed01fe9fffd826a27e1c1`.
- `Reports/h2-defect-embedding-20261207/deep_global_attempt.md`, blob `b15c383a5a1b62637b10fee345a2cc92b37323a0`.
- `Reports/completion-audit-20261207/completion_unbounded_x.md`, blob `922e9f4bc62d208ffc8ce9a8efafee753acf2c78`.
- `Reports/h2-further-proof-20261207/UNBOUNDED_X.md`.
- `Reports/global-budget-20261204/README.md` and `PSEUDOFOREST_BALANCE.md`, the latter blob `fe863fea7806e36d9750491474843388b6649423`.
- `Reports/prime-reuse-ray-20261206/PROOF.md`, blob `282432a4082dcc0fdeccf5737f66f5b0470d9c18`.
- `Reports/analytic-component-limits-20261206/PROOF.md`.
- `Reports/nested-ray-monomial-20261206/PROOF.md`.

The current ledger was searched for the earlier source-order, root-charge, reciprocity, graph-minor, logarithmic-form, variable-arity, and source-boundary arguments. This is a targeted mathematical audit with explicit primary local reads, not a claim to have individually re-proved every archived declaration or rerun every certificate. The parent assigned the primary external-literature audit to a separate investigator.

## 2. The exact equations that cannot be discarded

For positive a,e and a finite set P of distinct primes outside {2,5}, the necessary balance is

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.\tag{E}
\]

An ordinary prime has exactly one supplier on the left. Thus its row has

\[
p+1=2^{h_p}5^{w_p}\prod_{q\in C(p)}q,
\quad h_p\ge1,\quad w_p\ge0,
\]

with complete ordinary factorization, squarefree child factors, and unique ordinary parents. Children are strictly smaller than parents. The source forests D2,D5 are disjoint and exhaust P.

Let c=v5(2^a+1), X=c+W(D2), and Y=H(D5), with H the sum of h and W the sum of w. Cancelling actual edges gives

\[
H(D2)=a-Y,\quad W(D5)=e-X,
\]

\[
(1+2^{-a})F(D2)=5^X/2^Y,
\qquad (1+5^{-e})F(D5)=2^{Y+1}/5^X,
\]

where F(S)=prod over p in S of (1+1/p). Hence

\[
2^Y<5^X<2^{Y+1},\quad
Y=\lfloor X\log_2 5\rfloor,\quad
F(P)=\frac2{(1+2^{-a})(1+5^{-e})}.
\]

These are inherited exact identities. Their deduction was independently checked during this attempt. They do not bound X.

More importantly, if a complete ordinary forest has total charges H,W and root product R, any completion to (E) requires a partition R=R2 R5 satisfying

\[
5^c R2=2^H+1,\qquad 2R5=5^{W+c}+1,
\quad c=v_5(2^H+1).
\tag{S}
\]

These two complete integer equalities, together with the genuine-prime rows and unique supply, are sufficient as well as necessary. Keeping only the totals H,W loses the entire divisibility condition at every actual source root.

## 3. Attempt A: strengthen the two-source budget by matrix or logarithmic information

The natural supply matrix is

\[
M=\begin{pmatrix}a-Y&X\\Y+1&e-X\end{pmatrix}.
\]

Its column sums are a+1,e. Thus

\[
\operatorname{diag}(a+1,e)-M
=\begin{pmatrix}Y+1&-X\\-(Y+1)&X\end{pmatrix}.
\]

This rank-one matrix supplies no independent second phase inequality. Its odd-hub principal-minor interval is precisely

\[
5^X<2^{Y+1}<2\,5^X.
\]

The two logarithmic source surpluses are positive and add to log 2. No positive linear combination of the existing source-balance identities yields a new absolute X bound. This is the same obstruction proved in the completion audit, not a new theorem in this continuation.

I also checked whether the established half-charge, square-root loss, root-order, and cyclotomic packet bounds supply the missing term after summation. They do not do so by themselves: their right-hand costs contain the uncontrolled number of rows, retained charges, child products, or X itself. A sum of pointwise bounds on w_p adds a copy of e per row. Lower bounds on how much work a large source must do are consistent with the available work also tending to infinity.

The prime-index family e=4q, q prime greater than 18013, remains a useful test of any proposed general argument. It passes all literal five-exponent filters and has only the two source packets 626 and Phi_(8q)(5). No uniform bound on the latter packet's number of prime factors or descendant complexity has been established here. Its small packet count does not by itself bound the actual leaf or internal-exception counts. No existence of full (E) solutions or an unbounded-complexity admissible family is asserted.

**Failure point:** all of these arguments still permit the charged complexity to grow. Replacing the growth by an assumed uniform cap would simply insert the desired missing theorem.

## 4. Attempt B: derive a contradiction from the genuine-prime infinite limit

The prior uniform tail estimate is strong enough to make a precise unrestricted reduction. A complete ordinary forest has

\[
\log F(\{p>2^b\})\le (2b^2+6b+8)/2^b.
\tag{T}
\]

Here is the relevant derivation. Choose one child at every internal vertex; the selected edges partition the forest into ascending paths starting at distinct leaves. Along a path the value p-1 at least doubles. A leaf has ell+1=2^h5^w, h>=1,w>=0, so the number of possible leaf pairs with h+w=m is at most m. Summing the path reciprocal bound 4/max(2^b,ell+1) gives (T). There is no leaf-count, width, charge, depth, or exponent cutoff in the hypothesis.

If an actual family had X tending to infinity, both a and e would tend to infinity. Diagonal stabilization of membership of each ordinary prime, followed by (T), would produce an infinite set P_infinity of genuine primes with complete local successor rows, no ordinary supply collision, and

\[
F(P_\infty)=2.
\tag{I}
\]

The limit must be infinite: for any finite nonempty ordinary-prime support its largest label contributes an uncancelled ordinary prime in the denominator of F, so F cannot equal 2. The empty support has F=1.

This gives a serious sufficient target: exclude (I) using genuine primality and complete ordinary supply. It would close the unbounded-X escape branch, although the separate bounded-X obligation would remain.

However, no proof of that irrationality/exclusion statement was found. Three tempting shortcuts fail:

1. A local upper bound F<2 is false even for genuine finite noncolliding forests. The known exact E(18,4) support plus the independent prime leaf 31 exceeds 2. The stronger mod-3 local test has the explicit 37-prime counterexample in `deep_global_attempt.md`.
2. The established single-ray rational-limit prime-reuse theorem does not apply to infinitely many components or unrestricted merging/branching histories. The product of several irrational positive limits need not be irrational. Multiplicative independence at finite endpoints does not rule out a rational infinite product.
3. The analytic component generating functions may be transcendental while taking a specified rational value. The archived two-ray relaxed construction shows this logical obstruction already at bounded assigned five-degree. It is not a prime-forest counterexample, but it rules out the proposed analytic inference.

I considered retaining source-root predicates as well as prime membership in the diagonal limit. For every fixed prime one can indeed stabilize whether it divides either source. But a persistent ordinary prime with no parent in the limiting graph can be supplied by parents whose labels tend to infinity. Consequently it is not justified to assign every limiting root a persistent source order. This is exactly where full (S) loses information under pointwise limits. No argument excluding that loss was obtained.

**Failure point:** source compatibility at unbounded labels is not captured by the locally convergent abundance product. An irrationality theorem for the broader local class is a sufficient new arithmetic theorem, not an already-proved equivalent form of H2.

## 5. Attempt C: the canonical closure keeps every source factor and reduces the problem to a sign

Among the available reformulations, the canonical two-source closure retains the most directly relevant arithmetic without a fixed complexity hypothesis. For any proposed a,e, start with all ordinary prime factors of 2^a+1 and 5^e+1, recursively include all ordinary factors of p+1, and expand each distinct p exactly once even if it has multiple suppliers. This deterministic set U is finite by strict descent.

Let

\[
T=(2^a+1)(5^e+1)\prod_{p\in U}(p+1),\quad
B_2=v_2(T),\quad B_5=v_5(T),
\]

and let m_p=v_p(T)>=1 for p in U. Put

\[
D=\prod_{p\in U}p^{m_p-1},\quad E_{col}=\sum_{p\in U}(m_p-1),
\]

\[
A=(1+2^{-a})(1+5^{-e})F(U).
\]

Unique factorization gives the exact identity

\[
2^{B_2-a-1}5^{B_5-e}D=A/2.
\tag{C}
\]

The inherited theorem in `PSEUDOFOREST_BALANCE.md` proves

\[
B_2\ge a+1\quad\hbox{and}\quad B_5\ge e
\quad\Longleftrightarrow\quad
2^a5^e\prod_{p\in U}p\text{ is unitary perfect}.
\tag{V}
\]

The proof was read in full. It does not assume source disjointness: a collision yields D>=3^E_col, while a leaf/path reciprocal estimate bounds the increase of A too weakly to pay for that multiplicity. In particular, for E_col>=1 it proves

\[
(a+1-B_2)\log2+(e-B_5)\log5
>\log(250/247)+(E_{col}-1)\log(12/5)>0.
\]

When there is no collision and both budgets are sufficient, the same estimate makes A/2 a positive 2,5-smooth integer smaller than 2, hence equal to 1. Small endpoints are handled separately in the original proof. Thus neither squarefreeness nor exact equality is silently assumed in (V).

This identifies an exact unrestricted target for the assigned H2:

\[
\exists A_0\ \forall(a,e)\text{ satisfying its exponent filters},\quad
a>A_0\Longrightarrow
B_2<a+1\ \lor\ B_5<e.
\tag{G}
\]

Unlike an upper bound assumed on leaves or edits, (G) is directly equivalent to the needed exclusion of large exact completions. It allows every source factor, arbitrary root counts, and all descendants.

I tried to deduce (G) from collisions alone, from designated-leaf counts, and from source-order charge lower bounds. The collision theorem is already decisive **if a collision is forced**. The remaining difficulty is to force either a collision or a deficient distinguished-prime budget in every sufficiently large source pair. A finite set of protected low descendants does not do this: new large source factors can have changing supplier paths, and their total charge need not be bounded. The earlier explicit finite-congruence profiles show why fixed low source probes alone cannot force the missing assertion.

**Failure point:** no universal lower bound on collisions or positive budget deficit has been proved. Rephrasing (G) as an algorithm for each fixed pair does not establish that all sufficiently large pairs fail.

## 6. What this audit supports spending work on

The following priorities are justified by the precise remaining dependencies, not by a numerical probability of success:

1. Preserve (S), or equivalently the canonical full-source data in (C) and (V), throughout a general argument. A source-compatible arithmetic estimate forcing (G) would address the actual target directly.
2. Treat the growing-prime-index case as a required stress test. A theorem that only counts exponent divisors, orders of fixed primes, or finitely many cyclotomic packets does not cover it.
3. If using compactness, prove a new genuine-prime theorem excluding the rational abundance limit or retaining enough escaped-source information to force a contradiction. Do not insert fixed-ray or fixed-charge hypotheses after taking the limit.
4. Use the accepted bounded-leaf/internal-exception reduction only after an actual uniform bound has been obtained. It remains a valid endpoint for the proof, not evidence that its hypotheses already hold.

No additional finite source or congruence exclusions were pursued. No random-prime heuristic, unproved Wieferich claim, unbounded-variable S-unit assertion, or source-compatible model was invented to close the gap. No new Lean check, official submission, or GitHub mutation was performed by this child agent.

This continuation therefore supplies a checked route selection and explicit unsuccessful proof steps. It does **not** supply a new unconditional finiteness theorem. The unresolved arithmetic statement (G) and the alternative genuine-prime limit obstruction remain the points where a further proof must add information.
