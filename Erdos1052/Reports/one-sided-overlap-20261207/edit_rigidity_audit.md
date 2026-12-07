# Source-scale phase audit and a one-sided loss reduction

Date: 2026-12-07. Paper deductions only; no original H2 proof and no new formal verification.

## Primary objects checked

1. `Erdos1052/Reports/source-scale-phase-20261207/PROOF.md`, immutable commit `a0e4cbe3f8b3bf0c1341fe39c6d46d36c7b01342`, Git blob `8d3f32d55123f3c0ab8ff220141968b92355ffab`. Its complete text was fetched and read.
2. `source-boundary-20261207/README.md`, local exact published copy, Git blob `9e5c713246608adad1e371a5143c16eaaf57e3c6`.
3. Charged-order quadratic primary proof, blob `d1078203b3ba69b27e8f7e42204b5361d77cb6a5`, and stable-source-core primary proof, blob `be7e7f6585e43989c027c27a02ad9328917d2ec1`, both complete immutable texts fetched. These do not bound escaping charged-root orders or prove arbitrary support containment.
4. `new_continuity_sources/C01_direct-root-charge-20261207_PROOF.md`, the exact local primary text of the odd-binary-exponent result. It does not apply merely because the five-exponent is odd.
5. Grieve–Wang, *Greatest common divisors with moving targets and consequences for linear recurrence sequences*, [arXiv:1902.09109v2](https://arxiv.org/pdf/1902.09109), Theorem 1.2 on printed p.2 and height conventions on p.7. DOI [10.1090/tran/8220](https://doi.org/10.1090/tran/8220). Fresh retrieval explicitly identified the 10 August 2021 v2. This external theorem is used as a published input, not independently reproved here.

The audit is targeted. No claim of exhaustive archive-wide reproof or priority is made.

## 1. Definitions and the inherited phase theorem

An exact balance is

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,
\tag{E}
\]

with positive integers a,e and a finite set P of distinct ordinary primes, meaning primes other than 2 and 5. Define

\[
F(S)=\prod_{p\in S}(1+1/p).
\]

The intrinsic source forests D2 and D5 partition P. Their parameters are

\[
X=v_5(2^a+1)+\sum_{p\in D_2}v_5(p+1),
\qquad Y=\sum_{p\in D_5}v_2(p+1).
\]

Use primes for the second endpoint, U=P minus P', V=P' minus P, and

\[
U_b=D_b\setminus P',\qquad V_b=D'_b\setminus P.
\]

Write n2=a,n5=e and n2'=a',n5'=e'. Put

\[
M=\max(a\log2,e\log5,a'\log2,e'\log5),
\]

\[
L=\max_{b\in\{2,5\}}
\{\log(1+b^{n_b}(F(U_b)-1)),
\log(1+b^{n'_b}(F(V_b)-1))\}.
\]

The inherited source-scale phase theorem says that along any sequence with M tending to infinity and L=o(M), eventually X'=X,Y'=Y and no common prime changes source colour. It also gives

\[
|a-a'|\log2+|e-e'|\log5=o(M).
\]

The theorem does not itself establish L=o(M) for arbitrary pairs.

## 2. An exact one-sided estimate

The following estimate is an elementary additional deduction. It quantifies one circumstance in which a single uncoloured loss controls all four coloured losses. It requires no containment or fixed transfer.

Set

\[
s=\min(a\log2,e\log5,a'\log2,e'\log5),
\qquad E=F(U)-1\ge0.
\]

Then every pair of exact balances satisfies

\[
\boxed{
L\le M-s+\log(1+e^s E)+\log4.
}
\tag{1}
\]

This notation uses the real exponential e^s; it must not be confused with the integer five-exponent e.

### Proof

Cancellation in (E) yields

\[
F(P)=\frac2{(1+2^{-a})(1+5^{-e})}.
\]

After cancelling the common support from the pair,

\[
\frac{F(V)}{F(U)}
=\frac{(1+2^{-a})(1+5^{-e})}
{(1+2^{-a'})(1+5^{-e'})}.
\tag{2}
\]

All four corrections are at most t=exp(-s), with 0<t<=1. Dropping the denominator in (2),

\[
F(V)-1
\le(1+E)(1+t)^2-1
\le4E+3t.
\tag{3}
\]

Every coloured old edit is a subset of U and every coloured new edit is a subset of V. Thus each of their abundance excesses is at most 4E+3 exp(-s). Each associated source power is at most exp(M). Consequently

\[
\begin{aligned}
1+b^n(F(\mathrm{edit})-1)
&\le1+4e^M E+3e^{M-s}\\
&\le4e^{M-s}(1+e^s E),
\end{aligned}
\]

where the final inequality uses M>=s. Taking logarithms and then the maximum proves (1).

### Qualitative corollary

Suppose along a sequence of exact pairs

\[
M\longrightarrow\infty,\qquad M-s=o(M),
\qquad\log(1+e^M(F(P\setminus P')-1))=o(M).
\tag{4}
\]

Then L=o(M) by (1), so the inherited theorem fixes phase and common colours and makes both exponent differences sublinear in M. The last condition in (4) can equivalently be written with e^s in place of e^M under the middle condition. All four source logarithms are thus asymptotic to the same M; mere bounded-ratio comparability is insufficient for this corollary.

Only one direction of genuine support loss is assumed in (4). Gained labels are controlled by (2), rather than by an unsupported inference from convergence of the total abundance product.

### Consecutive-sequence consequence

There is no infinite sequence of exact balances for which all source logarithms tend to infinity and every consecutive pair satisfies (4).

Indeed the phase theorem makes X_j eventually constant. For fixed X, Y is fixed and |D5|<=Y. The inherited bounded-five-source argument then bounds e. One elementary way to see the last step is to suppose e tends to infinity and thin the bounded-cardinality sets D5 to a fixed finite core plus escaping labels. Their abundance products would converge to

\[
\frac{2^{Y+1}}{5^X}.
\]

But F(core) has reduced denominator dividing a product of ordinary primes, whereas the displayed rational has reduced denominator divisible by 5 (X>=1). This is impossible; for the empty core its product is 1, also different. Thus e cannot tend to infinity, contradicting the source-size assumption.

This excludes a conditional regime for arbitrary incomparable supports. It does not prove that any alleged infinite family admits an enumeration satisfying (4).

## 3. Quantitative old-side witness in a narrow source band

The inherited phase theorem supplies ineffective absolute epsilon>0 and M0 such that a sufficiently large pair with changed phase or a switched common prime has L>=epsilon M. Combining with (1) gives the exact implication

\[
\log(1+e^sE)\ge\epsilon M-(M-s)-\log4.
\tag{5}
\]

In particular, if all four source logarithms lie in [(1-epsilon/2)M,M], then for sufficiently large M,

\[
E\ge\tfrac18\exp(-s+\epsilon M/2)>0.
\tag{6}
\]

Thus the OLD support must genuinely lose a prime; one cannot attribute all change to gained vertices. Since |U|<=a<=M/log2 and F(U)<2, elementary expansion gives

\[
E\le 2|U|/\min U.
\]

It follows that some old lost p satisfies

\[
p\le\frac{16M}{\log2}\exp(s-\epsilon M/2).
\tag{7}
\]

If p belongs to the old b-source whose logarithm is s_b, then s_b>=s. Absorbing the polynomial factor for large M gives, for instance,

\[
p\le\exp(s_b-\epsilon M/3)
\le b^{(1-\epsilon/3)n_b}.
\tag{8}
\]

The same statement with endpoints exchanged gives a new-side witness in the same narrow band. They need not be in the same colour. Constants and sufficiently-large thresholds are ineffective because the inherited phase theorem is ineffective.

This is an old-side strengthening only in a narrow band. Without that band, the nonnegative term M-s in (1) may already be of order M, and (5) need not imply any positive old loss.

## 4. Audit of the inherited phase proof

No substantive gap was found in the supplied full primary proof, subject to its published Grieve–Wang input. The following points are necessary and were checked explicitly.

- The common support within one old or new source is downward closed. The complement is ancestor closed. The exact shifted-cut identity includes retained original source roots as well as retained children exposed by deletion. Empty cuts produce shift 1.
- The shifted smooth numerator and common-core ordinary root product are positive integer factors of b^n+J. If a source logarithm is o(M), this directly bounds both factors by exp(o(M)); no invalid large-coordinate gcd argument is used on that source.
- On a positive-scale source, J=exp(o(M)) is eventually less than b^n, so the own-base valuation equals the valuation of J. If the cross-charge has positive normalized size, both distinct-prime S-unit coordinates have height of order M. Fixed positive degree, coprimality, a nonzero constant term and slowly growing coefficient heights then meet Theorem 1.2's hypotheses. Restricting to a hypothetical bad subsequence and choosing the error parameter first is necessary because the theorem initially promises an infinite subset.
- A nonzero fixed character b^(un) g^(vk) cannot have height o(M) when both underlying prime-power heights are of order M. Distinct prime valuations make its height at least max(|u|n log b,|v|k log g). The small-coordinate case is handled separately, rather than incorrectly excluding this alternative there.
- Every common class D_i intersect D'_j is downward closed; no ordinary edge joins different classes. Its reduced abundance denominator is exactly its ordinary root product. This justifies both the common-core product partition and the coprime-denominator step after rational separation.
- At least one colour, rather than necessarily both colours, has both endpoint scales M+o(M). Its exact source ratio alone supplies the exp(-M+o(M)) phase error. The denominator bound exp(o(M)) then forces equality.
- The uniform prime witness is only a bound on at least one genuinely edited label. It is neither a global label cutoff nor an exponent bound.
- The final nested-chain conclusion additionally invokes the earlier close-inclusion theorem. It does not apply to arbitrary incomparable equal-phase pairs.

## 5. A precise same-base obstruction in the fixed-e residual

The fixed-e case already has fixed D5,X,Y and no colour switching. Let C=D2 intersect D2', H(C) its dyadic row charge, W(C) its five-charge and R_C its induced ordinary root product. Put

\[
d=Y+H(C),\quad k=X-W(C),\quad
D=5^kR_C-2^d.
\]

The two shifted cuts have

\[
J_a=2^{a-d}D,\qquad J_{a'}=2^{a'-d}D.
\tag{9}
\]

Here D is a positive odd integer. Its positivity follows from J_a>0, and oddness follows from R_C odd and d>=1. Formula (9) remains valid for empty edits. With Delta=a'-a, it gives the exact identity

\[
J_{a'}=2^\Delta J_a.
\tag{10}
\]

When Delta>=0 one might try to apply a moving gcd estimate to two shifted binary sources represented by x+J_a and 2^Delta x+J_a'. But (10) makes these polynomials proportional:

\[
2^\Delta x+J_a'=2^\Delta(x+J_a).
\]

They are not coprime. Treating the two binary powers as independent torus coordinates likewise leaves the character relation y/x=2^Delta; when Delta=o(a), its translating height is small and the exceptional alternative is available. Thus neither version supplies a contradiction in the residual equal-phase branch.

Even if both edits have source-scale small abundance, (9) only gives a-d=o(a) and log D=o(a) when a and a' are comparable on that scale. It says that the common core has almost full dyadic charge. It does not imply either edit is empty or that the supports are nested.

## 6. What remains unresolved

The one-sided estimate and its corollaries do not establish an unconditional overlap hypothesis. In particular:

1. Net abundance convergence permits positive loss and gain to cancel.
2. Pointwise stabilization does not give agreement below a source-dependent exponential threshold.
3. A large common-core boundary can be reattached by different high ancestor paths. The exact affine relations collapse to (9)–(10); they do not by themselves show uniqueness.
4. Bounded X bounds the number of charged labels but not their orders or heights. The existing quadratic theorem bounds a in terms of charged ROOT orders, not in terms of the number of such roots.
5. General fixed-X incomparable escape, even-a positive escaping charge, skew large edits and unbounded X remain outside the deductions here.

No new exact H2 witness or counterexample is asserted. No bounded computation establishes an asymptotic theorem. No remote file was changed by this reviewer.
