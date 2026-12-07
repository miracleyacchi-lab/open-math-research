# Terminal defect one does not yet remove the intermediate bound

2026-12-07 JST. Focused appendix to deep_fixed_e_attempt.md.

## Outcome

The bounded-defect termination theorem remains proved in its stated scope. The final attempt here does **not** remove its hypothesis that every intermediate defect is bounded by a fixed \(D\).

For an actual terminal forest, the last downward jump is governed by an exact source-cofactor identity. In the signed case, the same identity that forces a large penultimate defect also makes the return to one exact. Moreover, a known genuine solution has a final *pure unary* row sending defect \(3543\) to \(1\). Thus a proposed argument that such downward jumps must consume five-charge is false.

The control has \(e=4\), outside the assigned H2 condition \(e\ge41\). It neither constructs an unbounded family nor disproves a bound depending on \(e\). No new finite exclusions or numerical searches are used.

## 1. Definitions and the universal last-row identity

Use the exact balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,
\]

where \(a,e\ge1\) and \(P\) consists of distinct primes outside \(\{2,5\}\). Its ordinary prime supply determines complete binary and five-source forests \(D_2,D_5\). Write each ordinary row as

\[
p+1=2^{h(p)}5^{w(p)}\prod_{q\in C(p)}q.
\]

Set

\[
X=e-W(D_5),\qquad Y=H(D_5),\qquad
k=Y+H(S),\quad K=X-W(S)
\]

for a closed binary prefix \(S\), and let \(R\) be its root product. Its defect is

\[
\delta=5^K R-2^k.
\]

For an added row \(p=2^h5^wQ-1\), where \(Q\) is the product of its current child roots, the exact update is

\[
\delta'=2^h\delta-5^{K-w}R/Q. \tag{1}
\]

Every actual terminal binary forest has \(k=a\), \(K=c=v_5(2^a+1)\), and defect \(1\).

When \(D_2\) is nonempty, the last vertex in a bottom-up ordering is necessarily an actual binary source root. Call it \(p\), and put

\[
N=2^a+1,\qquad B=\frac{N}{5^c p}.
\]

Here \(B\) is the product of the other full binary roots. If the row of \(p\) has parameters \(h,w,Q\), the penultimate root product is \(BQ\), and its remaining charge is \(c+w\). Substitution into (1) gives

\[
1=2^h\delta_{\rm pen}-5^c B.
\]

Consequently,

\[
\boxed{\delta_{\rm pen}=\frac{1+N/p}{2^h}.} \tag{2}
\]

This holds for every actual last source root and every bottom-up ordering. It is independent of the five-charge \(w\) of that last row: the factors involving \(w\) have cancelled exactly.

In particular, (2) is both the formula for the preceding defect and the identity verifying its return to one. A large value of \(N/p\) is not an inconsistency in this final transition.

## 2. The signed lower bound also specifies the exact cancellation

Suppose \(a=2s\), with odd \(s\ge3\). Put

\[
A_\pm=2^s\pm2^{(s+1)/2}+1.
\]

These odd factors satisfy

\[
A_-A_+=N,\qquad \gcd(A_-,A_+)=1.
\]

Every ordinary source root \(p\) divides one of them and therefore satisfies \(p\le A_+\). Also \(2^{2s}\equiv-1\pmod p\) forces the multiplicative order of \(2\) modulo \(p\) to have exactly two factors of \(2\). Thus \(p\equiv1\pmod4\), and \(h(p)=1\).

Equation (2) becomes

\[
\boxed{
\delta_{\rm pen}=\frac{1+N/p}{2}
\ge \frac{1+A_-}{2}
=2^{s-1}-2^{(s-1)/2}+1.
} \tag{3}
\]

The return to one is simultaneously

\[
\boxed{1=2\delta_{\rm pen}-N/p.} \tag{4}
\]

Equations (3) and (4) are compatible at every size. The cofactor in the subtractive term grows with the forced peak. An argument using only the magnitude of that peak therefore has no contradiction to exploit.

This does not establish the existence of any unbounded actual family. It identifies what a proof ruling out such a family would still have to control: the source cofactor and its complete genuine-prime forest, not merely the fact that the penultimate defect is large.

## 3. Genuine-prime pure-unary return: an exact control

Use the already-known exact solution data

\[
a=18,\qquad e=4,
\]

\[
D_2=\{3,7,11,13,19,37,109\},\qquad
D_5=\{79,157,313\}.
\]

The source factorizations are

\[
2^{18}+1=5\cdot13\cdot37\cdot109,\qquad
5^4+1=2\cdot313.
\]

The complete ordinary rows are:

| Prime | Exact row |
|---|---|
| \(3\) | \(3+1=2^2\) |
| \(7\) | \(7+1=2^3\) |
| \(11\) | \(11+1=2^2\cdot3\) |
| \(13\) | \(13+1=2\cdot7\) |
| \(19\) | \(19+1=2^2\cdot5\) |
| \(37\) | \(37+1=2\cdot19\) |
| \(109\) | \(109+1=2\cdot5\cdot11\) |
| \(79\) | \(79+1=2^4\cdot5\) |
| \(157\) | \(157+1=2\cdot79\) |
| \(313\) | \(313+1=2\cdot157\) |

All labels are distinct ordinary primes. Each is supplied exactly once by the displayed sources or rows. The ordinary valuation identities therefore hold. The rows contribute \(H(D_2)+H(D_5)=12+6=18\); the five-source contributes one more factor of \(2\), giving \(a+1=19\). The binary source and rows contribute \(1+2+1=4\) factors of \(5\), giving \(e=4\). Thus these data satisfy the full exact balance, not only the local row equations.

Here \(X=3\), \(Y=6\). The bottom-up order

\[
3,\ 7,\ 11,\ 13,\ 19,\ 109,\ 37
\]

is valid. Its defects, including the empty prefix, are

\[
61,\ 119,\ 577,\ 1433,\ 1491,\ 2389,\ 3543,\ 1.
\]

Immediately before adding \(37\), the roots are \(13,19,109\), and

\[
k=17,\quad K=1,\quad R=13\cdot19\cdot109=26923.
\]

Thus

\[
\delta=5\cdot26923-2^{17}=3543.
\]

The last row is pure unary:

\[
37=2\cdot19-1,\qquad h=1,\quad w=0,\quad Q=19.
\]

Its exact update is

\[
\boxed{
\delta'=2\cdot3543-5\cdot13\cdot109
=7086-7085=1.
} \tag{5}
\]

This proves that positive five-charge and branching are not necessary for a return from defect \(3543\) to \(1\). Thus a general rule requiring such features at every downward return is false. The control does not rule out a quantitative restriction valid only beyond some proved bound. In particular it is not a counterexample to H2, because \(e=4<41\).

The same genuine solution was already a regression control for the main bounded-defect manuscript. The alternative ordering above isolates a pure unary last step. This is a direct calculation on known data, not a new search.

## 4. Where the bounded-defect locking proof loses its uniformity

For a pure unary update \(q\mapsto 2^h q-1\), let \(A=5^K B\), where \(B\) is the product of the other roots. Then

\[
Aq=2^k+\delta,\qquad A=2^h\delta-\delta'. \tag{6}
\]

A downward step \(0<\delta'<\delta\) is equivalent to

\[
(2^h-1)\delta<A<2^h\delta. \tag{7}
\]

There is no contradiction in this interval; the final transition has \(A=2^h\delta-1\).

If \(h\le k\), set \(s=k-h\) and \(z=\delta q-2^s\). Equation (6) implies

\[
2^h z=\delta'q+\delta>0.
\]

Since \(z\) is an integer, \(z\ge1\), and exact elimination gives

\[
A z=\delta^2+\delta'2^s.
\]

Therefore

\[
\boxed{
A\le\delta^2+\delta'\delta q.
} \tag{8}
\]

Under \(\delta,\delta'\le D\), (8) gives the cofactor bound
\(A\le D^2(q+1)\) used by the proved locking argument. Without the intermediate bound, the right-hand side of (8) grows with the defects. No cofactor bound in terms of \(X\), \(Y\), or \(e\) alone follows from this inequality. The proof also used bounded defects to guarantee \(h<k\) eventually; that step cannot simply be retained after removing \(D\).

For a pure unary signed final row, equations (2) and (4) give \(A=2\delta_{\rm pen}-1\), perfectly consistent with (8). The existing locking comparison therefore does not rule out this terminal return.

## 5. Prior overlap and the surviving gap

The alternative idea of forcing a zero-charge signed half was checked against the archived all-parity signed report, Reports/signed-all-parity-20261205/PROOF.md, blob
35caa8713d1e1ad361ee3d129b6e93d2057c7317, locally verified as even_source_prior_signed_all_parity.md.

For the admitted condition \(8\nmid e\) and signed exponents \(a\ge26\), that report already proves both signed half charges positive and both normalized half phases strictly between \(1\) and \(2\). Its pure minus-half contradiction and its description of the two disjoint rational limiting forests are inherited results, not new conclusions of this appendix.

No contradiction for the remaining positive-charge signed halves was obtained here. Neither (2), the large-peak bound (3), nor the genuine-prime update laws currently supply:

- a bound on the peaks in actual terminal forests;
- a bound on the number or sizes of downward returns;
- or a bound on their leaves, pure unary complexity, or incomparable supports.

No such bound is assumed. Conversely, no actual counterexample proves that such a bound is impossible.

**The precise outstanding step is to derive a uniform restriction on source-cofactor cancellations in complete genuine-prime terminal forests, strong enough to bound the intermediate defects or to replace that bound in the termination proof. That step remains unproved.**

The bounded-defect theorem is unchanged, and H2 is not claimed proved.
