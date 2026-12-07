# One-sided overlap, signed lost roots, and the fixed-phase obstruction

2026-12-07 JST. Continuation of the exact Erdős 1052 H2 research.

**Status.** Three quantitative deductions are recorded below, together with a correction to the remaining-case classification and a primary-source applicability audit. The original H2 statement and Erdős #1052 remain open. No uniform bound on \(a\), \(e\), or \(X\) is proved. The new deductions are paper proofs; no new analytic theorem has been formally verified.

The new one-sided estimate is elementary and its phase consequence uses the previously recorded source-scale phase theorem. The explicit signed lost-root bound integrates the older signed antichain theorem with the exact factorization. The signed turnover estimates are elementary consequences of the existing signed-half identities. These attributions matter: the older exclusion of signed nested and approximately nested families is not counted as a new result.

## 1. Exact target, definitions, and continuity

The target remains

    Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2

Its exact declaration is included in TARGET_H2.txt, original Git blob b9ea54b770ec502f2dc5884bfa3e4178546b9985. It requires \(e=v_5(N)\ge41\), permits even \(e\), and imposes the displayed odd-\(e\) condition only when \(e\) is odd. Here \(a=v_2(N)\); the separate integer \(v_2(a)\) must not be confused with \(a\).

The necessary exact balance is

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

The exponents \(a,e\) are positive and \(P\) is a finite set of distinct primes other than 2 and 5. An ordinary prime means precisely such a prime. Unique ordinary supply produces two disjoint, complete intrinsic forests \(D_2,D_5\). If an ordinary prime \(q\) divides \(p+1\), it is a child of \(p\); every such child is present and is smaller than \(p\). A true source root divides \(2^a+1\) or \(5^e+1\), respectively.

For a vertex set \(S\), put

\[
F(S)=\prod_{p\in S}(1+1/p),\quad
H(S)=\sum_{p\in S}v_2(p+1),\quad
W(S)=\sum_{p\in S}v_5(p+1).
\]

The inherited parameters and identities are

\[
c=v_5(2^a+1),\quad X=c+W(D_2),\quad Y=H(D_5),
\]
\[
H(P)=a,\quad c+W(P)=e,\quad
Y=\lfloor X\log_2 5\rfloor,\quad
T=\frac{5^X}{2^Y}\in(1,2),
\]
\[
(1+2^{-a})F(D_2)=T,\qquad
(1+5^{-e})F(D_5)=2/T. \tag{1}
\]

The previous all-exponent 41 exclusion gives \(c\le1\). It does not bound \(X\), which also counts the charges of all binary rows.

This continuation began from main e0edfa1db84596a13e94005f5c7f829e191d3baa and ledger 8d1de17e30da9cc368431605e2a545db4a14216d. The new source-scale-phase entry and its complete original proof were read, together with the relevant older originals. Workflow, verification instructions, and the source pointer were checked. This is a targeted continuity audit, not a new proof of every archive entry or an assertion that every publication worldwide was retrieved.

## 2. New exact reduction from one-sided genuine loss

Take any two actual balances, with primes denoting the second endpoint. Let

\[
U=P\setminus P',\qquad V=P'\setminus P,
\]
\[
U_b=D_b\setminus P',\qquad V_b=D'_b\setminus P
\quad(b=2,5).
\]

These are genuine deletions/additions. A common label moving from one source to the other does not belong to these sets.

Let \(n_2=a,n_5=e\), with corresponding primed exponents, and define

\[
M=\max(a\log2,e\log5,a'\log2,e'\log5),\qquad
s=\min(a\log2,e\log5,a'\log2,e'\log5),
\]
\[
L=\max_{b=2,5}
\left\{
\log(1+b^{n_b}(F(U_b)-1)),
\log(1+b^{n'_b}(F(V_b)-1))
\right\}.
\]

The logarithm is natural, and \(\exp\) denotes the real exponential.

**Proposition 1.** Every pair of exact balances satisfies

\[
\boxed{
L\le M-s+
\log\!\left(1+\exp(s)\bigl(F(P\setminus P')-1\bigr)\right)
+\log4.
} \tag{2}
\]

**Proof.** Set \(E=F(U)-1\) and \(t=\exp(-s)\le1\). Cancelling common ordinary factors from (E),

\[
\frac{F(V)}{F(U)}
=\frac{(1+2^{-a})(1+5^{-e})}
{(1+2^{-a'})(1+5^{-e'})}.
\]

All four corrections are at most \(t\), so

\[
F(V)-1\le(1+E)(1+t)^2-1\le4E+3t.
\]

Each of the four coloured edits is a subset of \(U\) or \(V\), and its source power is at most \(\exp(M)\). Therefore

\[
1+b^n(F(\text{edit})-1)
\le1+4\exp(M)E+3\exp(M-s)
\le4\exp(M-s)(1+\exp(s)E).
\]

Taking logarithms proves (2).

### 2.1 Consequences using the inherited phase theorem

The prior source-scale phase theorem states that \(M\to\infty\) and \(L=o(M)\) force eventual equality \(X'=X,Y'=Y\), no common ordinary prime changing source, and

\[
|a-a'|\log2+|e-e'|\log5=o(M).
\]

Its input is Grieve–Wang's moving-target gcd theorem, with the small-coordinate and exceptional-character cases explicitly treated in its proof. That analytic application was independently reviewed again here.

By (2), it is sufficient to assume only

\[
M-s=o(M),\qquad
\log\!\left(1+\exp(M)(F(P\setminus P')-1)\right)=o(M).
\tag{3}
\]

Thus when all four source logarithms are asymptotic to the same scale, only one direction of genuine loss needs to be assumed small. The gained side follows from the exact balance. Mere comparability by a fixed ratio does not give \(M-s=o(M)\).

There is no infinite consecutive sequence of exact balances with both sources diverging and with (3) for every late consecutive pair. It would have eventually constant \(X\), whereas fixed \(X\) bounds \(e\). For completeness, at fixed \(X\), \(|D_5|\le Y\). If \(e\) escaped, a subsequence of these bounded-cardinality sets would consist of a fixed finite core and escaping labels. Its abundance would converge to \(2^{Y+1}/5^X\), whose reduced denominator contains 5; a finite ordinary-prime product has no factor 5 in its reduced denominator. This is impossible.

This conclusion does not establish (3) for arbitrary families.

### 2.2 Both directions require a witness in a narrow source band

The inherited phase theorem supplies ineffective absolute \(\epsilon>0,M_0\) such that changed phase or changed common colour implies \(L\ge\epsilon M\) for \(M\ge M_0\). Combining with (2),

\[
\log(1+\exp(s)E)
\ge\epsilon M-(M-s)-\log4. \tag{4}
\]

If \(s\ge(1-\epsilon/2)M\), then for all sufficiently large \(M\),

\[
E\ge\tfrac18\exp(-s+\epsilon M/2)>0.
\]

Since \(E\le2|U|/\min U\), and \(|U|\le a\le M/\log2\), there is a genuinely lost prime

\[
p\le\frac{16M}{\log2}\exp(s-\epsilon M/2).
\]

If that prime belongs to the old \(b\)-source, then, after increasing the threshold,

\[
p\le b^{(1-\epsilon/3)n_b}. \tag{5}
\]

Interchanging endpoints gives a genuine added prime as well. The colours need not agree. These are witness bounds for a pair in a specified source band, not global bounds on all primes or exponents.

Full proof and independent review are in edit_rigidity_audit.md and even_source_independent_review.md.

## 3. Explicit true-root loss on the signed binary branch

Write \(a=2s\) with \(s\) odd. The elementary coprime factorization is

\[
2^a+1=A_+(a)A_-(a),\qquad
A_\pm(a)=2^{a/2}\pm2^{(a+2)/4}+1.
\tag{6}
\]

Every ordinary binary root divides one of these factors and every descendant is smaller than its root. Hence every vertex of \(D_2\) is at most

\[
R(a)=2^{a/2}+2^{(a+2)/4}+1. \tag{7}
\]

The older all-parity signed antichain theorem already excludes proper binary inclusion at fixed \(X\) with old \(a\ge6\) and a signed destination \(a'\ge26\), assuming \(8\nmid e,e'\). This conclusion is elementary within that original proof; its separate no-carry/Matveev argument is not needed for the antichain statement.

**Proposition 2.** For two exact balances with

\[
8\nmid e,e',\quad X=X',\quad
a\ne a',\quad a,a'\ge26,\quad a\equiv a'\equiv2\pmod4,
\]

there is a true old binary source root \(p\notin D'_2\), and

\[
\boxed{
p\le R(a),\qquad
F(D_2\setminus D'_2)-1\ge\frac1{R(a)}.
} \tag{8}
\]

**Proof.** If all old roots were retained in \(D'_2\), their intrinsic descendant closures would be retained, giving inclusion. Equality of forests and \(X\) gives equality of \(a\); proper inclusion contradicts the existing theorem. Thus a root is missing. Apply (7) and its individual factor \(1+1/p\).

This also holds in the reverse direction. If \(e'=e\), then \(D'_5=D_5\) by intrinsic closure of the same source. The root cannot switch into that fixed five forest, so it is genuinely absent from \(P'\):

\[
F(P\setminus P')-1\ge1/R(a). \tag{9}
\]

If \(e\) changes, (8) alone must not be called genuine deletion.

### 3.1 Quantitative consequence even when \(e\) varies along a sequence

Suppose an exact sequence has \(a_j\to\infty\), \(a_j\equiv2\pmod4\), \(8\nmid e_j\), and \(X_j\le K\). Put

\[
G_j=\limsup_{k\to\infty}\bigl(F(P_j\setminus P_k)-1\bigr).
\]

Then

\[
\boxed{\liminf_{j\to\infty}2^{a_j/2}G_j\ge1.} \tag{10}
\]

Indeed bounded \(X\) gives finitely many possible \(e_j\). After the finitely recurring values have disappeared, each old \(e_j\) recurs arbitrarily late. Compare only such later members; their \(X\) agrees and (9) applies. Thus \(G_j\ge1/R(a_j)\), and

\[
\frac{2^{a_j/2}}{R(a_j)}
=\frac1{1+2^{-(a_j-2)/4}+2^{-a_j/2}}\longrightarrow1.
\]

The old approximate-overlap report already excluded the signed branch under its coloured small-loss hypothesis. Equation (10) is an explicit genuine, uncoloured quantitative integration; it is not a new proof that arbitrary incomparable families are finite.

Full scope, exact source examples, and the prior theorem recovery are in even_source_signed_loss.md.

## 4. A stronger signed turnover scale, with an explicit migration alternative

This statement uses the two signed factors separately. With equal ordered phases as specified below it needs no restriction on the parity or dyadic valuation of the five-exponents. Suppose

\[
a=4m+2<a'=4m'+2,\qquad m\ge6.
\]

Let \(S_\pm,S'_\pm\) be the complete forests belonging to \(A_\pm,A'_\pm\). Set

\[
x=2^{-m},\quad f_\pm(x)=1\pm x+x^2/2,\quad
U_\pm=f_\pm(x)F(S_\pm).
\]

Assume the ordered half phases agree:

\[
U'_+=U_+,\qquad U'_-=U_-.
\tag{11}
\]

Equal total \(X\) alone is not (11). In a bounded-\(X\) family, the relevant ordered phases take finitely many values, so a subsequence with (11) can be extracted. This finite-value fact also follows directly from \(1/2<U_\pm<3\) and \(U_\pm=5^{W_\pm}/2^{z_\pm}\), \(0\le W_\pm\le K\), \(z_\pm\) integral; no new logarithmic estimate is required for that extraction.

**Proposition 3.** Under these assumptions,

\[
\boxed{
F(S_-\setminus S'_-)-1\ge x/2,\qquad
F(S'_+\setminus S_+)-1\ge x/2.
} \tag{12}
\]

There is no restriction on \(a'/a\).

**Proof.** Since \(x'=2^{-m'}\le x/2\), direct expansion gives

\[
f_-(x/2)-(1+x/2)f_-(x)
=x^2(1-2x)/8\ge0,
\]
\[
f_+(x)-(1+x/2)f_+(x/2)
=x^2(2-x)/16\ge0.
\]

Monotonicity of \(f_\pm\) gives the corresponding abundance ratios at least \(1+x/2\). Cancelling intersections cannot decrease the numerator's required excess, proving (12).

The old minus difference contains a prime

\[
p\le2a\,2^m.
\]

Using the inherited exact reciprocal-tail estimate, both sets in (12) have a prime at most

\[
2^{m+\operatorname{bitlength}(m+X+6)+4}
\le32(m+X+6)2^m. \tag{13}
\]

Because \(X\le a/2\), this is \(O(a\,2^{a/4})\), independent of the larger exponent. The endpoint inequality in (13) is non-strict: equality in the power-of-two comparison can occur.

### 4.1 Which primes actually disappear?

At fixed \(e\), define

\[
U_-=S_-\setminus P',\quad
V_+=S'_+\setminus P,\quad
C_{-+}=S_-\cap S'_+.
\]

The set \(C_{-+}\) consists of primes retained in both solutions but moved from the minus half to the plus half. There are exact disjoint decompositions

\[
S_-\setminus S'_-=U_-\sqcup C_{-+},\qquad
S'_+\setminus S_+=V_+\sqcup C_{-+}.
\]

Consequently

\[
\boxed{
F(C_{-+})-1\ge x/5
\quad\text{or}\quad
F(U_-)-1\ge x/5\ \text{and}\ F(V_+)-1\ge x/5.
} \tag{14}
\]

If the migration excess is smaller than \(x/5\), divide the two inequalities (12) by \(1+x/5\); the remaining excess is greater than
\((3x/10)/(1+x/5)\ge x/5\).

Thus quarter-scale signed turnover cannot be promoted to quarter-scale genuine deletion without handling migration. The explicit square-root genuine loss in (9) and the quarter-scale alternative (14) concern different statements.

Full proofs, endpoint controls, and prior-tail attribution are in edit_rigidity_signed_turnover.md.

## 5. The fixed-\(e\) gcd obstruction is exact

For a fixed-\(e\) pair with \(a'\ge a\), let \(I=D_2\cap D'_2\), \(R_I\) its induced root product, and

\[
d=Y+H(I),\quad k=X-W(I),\quad
\Delta=5^kR_I-2^d.
\]

Then \(d\le a\le a'\), and \(\Delta\) is a positive odd integer. The shifted-source integers are exactly

\[
J_a=1+(2^a+1)(F(D_2\setminus I)-1)=2^{a-d}\Delta,
\]
\[
J_{a'}=2^{a'-d}\Delta.
\tag{15}
\]

These are inherited common-core defect identities, integrated here to audit a proposed next step. They imply

\[
2^{a'}+J_{a'}=2^{a'-a}(2^a+J_a),
\]
\[
\boxed{\gcd(2^a+J_a,2^{a'}+J_{a'})=2^a+J_a.} \tag{16}
\]

The polynomials \(x+J_a\) and \(2^{a'-a}x+J_{a'}\) are proportional. Grieve–Wang's coprimality premise therefore fails. Using two same-base coordinates instead leaves an actual multiplicative dependence; the exception cannot be dismissed.

The source-scale small-edit hypothesis at fixed \(e\) is equivalent to

\[
a'-d=o(a'),\qquad \log\Delta=o(a').
\tag{17}
\]

Indeed each edit logarithm differs from \(\log J\) by at most its source correction, and the largest shift is \(J_{a'}\). Moreover,

\[
\Delta=2^d\left(\frac{T}{F(I)}-1\right).
\]

Thus the common core would need exponential accuracy \(T/F(I)-1=2^{-d+o(d)}\), not merely convergence to \(T\). Neither fixed \(e\) nor pointwise stabilization provides (17).

The complete audit and independent exact checks are in continuation_audit_fixed_e.md.

## 6. Prior-result correction and the remaining problem

The signed-all-parity original already closes fixed-\(X\) inclusion into a large signed destination. The approximate-overlap original already closes the signed branch under square-root approximate inclusion, for both \(e\)-parities. The phrase “general even-\(a\) fixed-\(X\) inclusion remains open” in recent summaries must therefore be read with this signed branch removed. High dyadic \(v_2(a)\) and arbitrary incomparable supports are separate cases.

The odd-\(a\) direct-root charge theorem cannot simply be transferred to even \(a\). The fully checked ordinary-admissible source

\[
2^{22}+1=5\cdot397\cdot2113
\]

has true roots 397 and 2113 with zero own five-charge, while their descendants 199 and 19 carry the positive charges. All its ordinary rows and supplies are valid. This is a one-source example, not an exact E or H2 example, and no compatible five completion is asserted.

| Regime | Current conclusion |
|---|---|
| Arbitrary E pairs | Exact one-sided estimate (2); no automatic small-loss premise. |
| Four source logs asymptotic to one scale, with one-sided source-scale small loss | Phase/colour rigidity; no divergent consecutive sequence with both sources escaping. |
| Fixed \(X\), large signed \(a\), binary inclusion | Already excluded by the prior antichain theorem. |
| Bounded \(X\), arbitrary signed family | Explicit genuine loss obstruction (10) and, after fixed-phase extraction, alternative (14); arbitrary incomparable families remain. |
| Bounded \(X\), odd-\(a\) nested families or stabilized charged labels | Earlier direct-root results retained; unrestricted escaping-charge/incomparable cases are not thereby closed. |
| Bounded \(X\), high dyadic even \(a\) | Not closed by this continuation. |
| Unbounded \(X\), arbitrary overlap and source skew | No global contradiction obtained. |

The exact H2 bound would require both a uniform bound on \(X\) and, for every bounded \(X\)-range, a uniform bound on \(a\); the inherited five-side bound then controls \(e\). None of the new witness bounds is such a global exponent bound. H2 is also one reduction branch, not automatically the entire original Erdős problem.

## 7. Primary literature audit

The following primary sources were retrieved again, with their hypotheses checked.

1. M. V. Subbarao and L. J. Warren, “Unitary perfect numbers,” Canadian Mathematical Bulletin 9 (1966), 147–153, [DOI 10.4153/CMB-1966-018-4](https://doi.org/10.4153/CMB-1966-018-4). Theorems 3–4 fix the exponent of 2 or the total number of distinct prime factors. Fixing only the exponent of 5 does neither. Its bounded-component compactness proof cannot be applied to the unbounded number of pure rows.
2. S. W. Graham, “Unitary Perfect Numbers with Squarefree Odd Part,” Fibonacci Quarterly 27 (1989), 317–322, [primary scan](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf). In (E), the squarefree odd-part classification directly concerns \(e=1\), whereas H2 requires \(e\ge41\).
3. N. Grieve and J. T.-Y. Wang, “Greatest common divisors with moving targets and consequences for linear recurrence sequences,” Transactions of the AMS 373 (2020), 8095–8126, [DOI 10.1090/tran/8220](https://doi.org/10.1090/tran/8220), [arXiv 1902.09109](https://arxiv.org/pdf/1902.09109). The retrieved PDF identifies v2, 10 August 2021. Theorem 1.2, the full-place logarithmic gcd, and the fixed-character formulation in the proof were checked. It is a cited input, not newly reproved or formalized.
4. T. Maciejewski, “Bounded-box reductions in the Subbarao–Warren problem for unitary perfect numbers,” [arXiv 2605.20475v2](https://arxiv.org/abs/2605.20475), revised 24 May 2026. Its primary abstract explicitly distinguishes bounded-box/frontier results from finiteness; it is not a global bridge for H2.

The public [Erdős Problems entry](https://www.erdosproblems.com/1052) retrieved through search and the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean) remain open. The direct Erdős page and the previously cited Hargrave Zenodo endpoint did not both yield fresh full texts here; older archived Hargrave audits were not silently represented as a new full-version review.

## 8. Verification and deliverables

Every new mathematical note and every executed verification script is included in full. Exact checks use integers and fractions. The three true E controls are \((a,e)=(2,1),(6,1),(18,4)\), all outside H2. The signed factor and turnover checks include synthetic rational controls; no actual large signed pair or new H2 example was found. Complete one-source/component controls are labelled separately from full E examples.

All four new scripts are replayed with the isolated standard-library Python invocation, and their stdout is compared byte-for-byte with the recorded JSON. Source manifests identify immutable originals and independently computed Git blob hashes. Counts overlap and are not evidence of an asymptotic theorem by enumeration.

The earlier arithmetic-helper workflow 47716671746 at 22696925f5ea481adb167e605e5cd729ada8481c was read-only checked as completed/success. This does not certify the analytic theorem or H2. No new Lean module, official checker, submission, PR, or role/lease action was performed in this continuation.

Publication records and exact file hashes are in verification.json. The shared ledger is appended only after a fresh read, preserving its entire existing prefix, and all report files are read back at the immutable report commit.
