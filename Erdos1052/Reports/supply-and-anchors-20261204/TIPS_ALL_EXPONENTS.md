# Exact enumeration at every repeated-five exponent

Consider unitary perfect numbers in which \(5^e\), \(e\ge2\), is the only repeated odd prime power. An odd block \(p^v\) is an anchor if \(v>1\) or \((p+1)/2\) is not an odd prime. **Wall's number is the only such number with at most twelve anchors.** The enumeration includes both parities and all possible values of \(e\). It also recovers Wall's full factorization without giving it as input.

The following proof gives an independent implementation of the ordered-endpoint search, using a larger analytic upper bound and direct rational accumulation along each run. The [independent program](verify_tip_completions.py) records completed forests and exact unitary-perfect matches in the [output](TIPS_ALL_EXPONENTS_LOG.txt). The [separate ordered-endpoint implementation](verify_ordered_tips.py) uses a different root cutoff. It recovers the same matches.

For a number outside the four previously classified small examples, the binary exponent is \(a\ge11\). With at most 74 anchors, 3 is present by the [missing-prime estimate](MISSING_PRIMES.md); here it is a singleton. The runs at 3 and 5 are isolated: the possible successor of 3 is the repeated 5, and that of 5 is the composite 9. Every other odd block is a singleton. A nonanchor \(p\) has the predecessor \(q=(p+1)/2\); this is a divisor of \(\sigma^*(N)\) and hence of \(N\). Conversely the only regular successor of any \(q\) is \(2q-1\). Thus the odd labels form disjoint runs with successors \(q\mapsto2q-1\).

List the other anchors in increasing order. If \(b\) is next, every odd prime \(q\ne5\) dividing \(b+1\) is less than \(b\). It belongs to a previously included run. In such a run every vertex except its greatest label has already received a copy from its successor. Since \(q\) is a singleton it can receive no second copy. The last vertex may also be spent, so maintain a set of available endpoints by deleting each selected one. Initially only 3 is available. Consequently
\[
 b+1=2^h5^w\prod_{q\in J}q,\qquad h\ge1,\quad w\ge0,
\]
for a subset \(J\) of current endpoints. This generation allows endpoints that would also be supplied by a future external source, which widens the enumeration. Require \(b\) prime, larger than the last anchor and distinct from all existing labels. When \(h=1\) and \(w+|J|=1\), the new singleton would be a regular extension and is excluded. For each admissible \(b\) try every prime prefix \(b,2b-1,\ldots,z\), discard overlaps, delete \(J\) and insert \(z\) into the available set.

Let \(C\) be the enumerated ordinary abundancy, excluding 5. Let \(H,W\) be the contributions of the ordinary labels' shifted factors to the 2- and 5-adic valuations. Each additional regular step adds exactly one to \(H\) and zero to \(W\). Also \(v_2(5^e+1)=1\), so on completion the exact incoming budgets force
\[
 a=H,\qquad e=W+v_5(2^H+1),\qquad
 C(1+5^{-e})=\frac{2}{1+2^{-H}}.
\]
The last equality is the unitary-perfect equation and is tested without rounding. In the second equation the extra term vanishes except when \(H\equiv2\bmod4\), in which case it equals \(1+v_5(H)\) by LTE.

To bound \(b\) during the recursion write \(r\) for the remaining number of anchors, \(T_a=2/(1+2^{-a})\), and choose a required exponent floor \(e_0\ge2\). Discard \(C\ge2\). Let \(E\) be the least integer \(\ge e_0\) with \(C(1+5^{-E})<2\). For integers \(a\ge\max(11,H+r)\) with \(T_a>C\), choose the least \(e\ge E\) with \(C(1+5^{-e})<T_a\). Compute the minimum
\[
 \rho=\min_{a}\frac{T_a}{C(1+5^{-e})}>1.
\]
Only finitely many \(a\)'s need be inspected. As \(T_a\) increases to 2, \(e\) eventually equals \(E\). Thereafter the quotient increases. For every genuine completion the product of its last \(r\) run weights is at least \(\rho\). Each is less than \((b+1)/(b-1)\). If \(b-1>2r\), Bernoulli's inequality gives the conservative implication
\[
 \rho<\left(1+\frac2{b-1}\right)^r
 \le \frac1{1-2r/(b-1)}
 \quad\Longrightarrow\quad b<1+\frac{2r\rho}{\rho-1}.
\]
The bound also covers \(b-1\le2r\). Every step therefore has a finite search space, even though the exponents and possible labels have no input cutoff. The number of anchors falls at every step.

For ten anchors the independent search completed 346481 terminal forests. Of these, 346270 had inferred \(e\ge2\), and none obeyed the abundancy equality. Nine and eight anchors gave 36403 and 3814 terminal forests, with no equality. Only seven anchors gave an equality, at \(a=18,e=4\), with odd labels \(3,5,7,11,13,19,37,79,109,157,313\). Multiplication yields \(146361946186458562560000\). The candidate counts can vary with safe upper bounds and early pruning; it is the completeness argument and the final equality that support the classification.

For the more restrictive exponent floor \(e_0=41\), this independent Bernoulli-cap search completed 162371 terminal geometries at eleven anchors and 1442184 at twelve. None had adequate five-exponent at eleven anchors. Exactly two did at twelve, and both failed the rational equality. The independent primary implementation reached two and rejected both as well. This proves that any solution of the repository's H2 conditions has at least thirteen anchors.

At eleven anchors and all exponents \(e\ge2\), the independent run completed 3373305 forests, of which 3373002 had adequate five-exponent and none gave equality. The separate implementation, using its slightly tighter root ceiling, completed 3372637 forests with 3372334 eligible and none exact.

A separate exact-integer enumeration then reached thirteen anchors. It keeps the product of the open endpoints as the denominator at every step, using the identity that ordinary abundancy is the ratio of the accumulated powers of 2 and 5 to this product. For the last anchor with positive five-charge, the third regular extension is zero modulo 5 and exceeds 5. Thus its extension count is at most two. This gives a stronger safe last-step pruning bound for the binary valuation. With the exponent floor 41 the enumeration visited 5924531 nodes at thirteen anchors and finished 5152 candidate configurations after pruning. Of those, exactly 735 meet the exponent floor and none is exact. This independently confirms the primary search's 735 rejections. Thus the H2 hypotheses require at least **fourteen anchors**. [Standalone BigInt verifier](verify_tip_integer.js) · [Independent high-exponent replay](TIPS_HIGH_EXPONENTS_LOG.txt)

At twelve anchors and all exponents \(e\ge2\), the integer verifier visited 40541205 nodes and completed 32739704 candidate configurations. Of these, 32739204 reached the exponent floor, and none satisfied the unitary-perfect equality. This extends the sole-Wall classification to twelve anchors. Reproduce this last row with `node verify_tip_integer.js 2 12`.
