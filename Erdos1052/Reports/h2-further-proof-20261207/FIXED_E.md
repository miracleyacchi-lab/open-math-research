# Fixed-five-exponent continuation: harmonic means and the exact exceptional-row count

2026-12-07 JST. Reviewer: `/root/continuation_audit`.

Target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`, with the complete unchanged premises in `TARGET_H2.txt`. In particular, even five-exponents are included, \(e\ge41\), and \(8\nmid e\).

**Result.** This targeted search found no verified primary theorem that fixes only the odd squarefull part \(5^e\) and bounds the remaining binary exponent. The harmonic-number route has an exact missing-parameter obstruction, proved below. A useful elementary consequence of the already available forest-complexity theorem is that a hypothetical fixed-e divergent family must contain unboundedly many **uncharged rows with \(v_2(p+1)\ge2\)**; unboundedly many pure multiplier-two rows alone cannot support such a family. In fact the unbounded rows may be required to lie in the class \(p\equiv7\pmod8\). These are necessary conditions and conditional reductions, not a solution of H2.

No remote files were modified. No upstream API request, formal checker run, or proof submission was made for this continuation.

## 1. The targeted literature question

The known fixed-\(v_2(n)\) and fixed-\(\omega(n)\) theorems do not fix only \(e=v_5(n)\). The fresh search therefore focused on fixed odd squarefull parts, fixed repeated-prime support, unitary harmonic means, and finiteness parameters in related divisor theories.

### Primary findings and actual scope

| Primary source | What was directly verified | Why it does not supply fixed-e finiteness |
|---|---|---|
| P. Hagis, Jr. and G. Lord, “Unitary harmonic numbers,” *Proceedings of the AMS* **51** (1975), 1–7, DOI [10.1090/S0002-9939-1975-0369231-9](https://doi.org/10.1090/S0002-9939-1975-0369231-9); authors' [1984 letter and Wall's response](https://www.mathstat.dal.ca/FQ/Scanned/22-4/letter.pdf), *Fibonacci Quarterly* **22** (1984), 365 | The authors explicitly identify their Theorem 2 as finiteness with fixed \(\omega(n)\). The original AMS PDF was not retrieved in this session; the complete authors' letter was read. | For a unitary perfect integer the unitary harmonic mean is \(2^{\omega(n)-1}\). Fixing \(e\) fixes neither this mean nor \(\omega(n)\). |
| E. Hasanalizade, “Upper Bounds for Infinitary Harmonic Numbers and Infinitary Harmonious Tuples,” *Bulletin of the Australian Mathematical Society* **114** (2026), 221–227, DOI [10.1017/S0004972726101324](https://doi.org/10.1017/S0004972726101324), [publisher full text](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/upper-bounds-for-infinitary-harmonic-numbers-and-infinitary-harmonious-tuples/C279A32C3F4F71DB46A7573D03793AF8) | Definitions, Theorems 1.1–1.2, Lemmas 2.4–2.5, and their proof interfaces were read. Theorem 1.1 depends on the infinitary harmonic mean or the number of binary prime-power components. Lemma 2.4 reproduces a positive-product crossing bound attributed to Goto. | Infinitary divisors use the binary expansion of prime exponents; they are different from unitary divisors. Exact (E) does not assert an integer infinitary harmonic mean. Its component count also includes every ordinary prime, which remains unbounded. |
| T. Goto, “Upper Bounds for Unitary Perfect Numbers and Unitary Harmonic Numbers,” *Rocky Mountain Journal of Mathematics* **37** (2007), 1557–1576, DOI [10.1216/rmjm/1194275935](https://doi.org/10.1216/rmjm/1194275935); [author publication list](https://www.ma.noda.tus.ac.jp/u/tg/html/list-e.html) | Bibliographic identity was confirmed previously on the author's page. A related crossing lemma is now available in the 2026 primary paper above. No new full-text read of Goto is claimed. | The relevant bounds retain a number-of-components or a harmonic-mean parameter. A sharper function of that parameter does not bound the parameter itself. |
| J. DeBoer, “Non-Existence of Certain Unitary Perfect Numbers,” *Pi Mu Epsilon Journal* **9**, no. 9 (Fall 1993), 601–606; [journal issue record](https://www.jstor.org/stable/i24336917), [article record](https://www.jstor.org/stable/24339941) | The journal's catalogue and the [publisher's author-award record](https://pme-math.org/richard-v-andree-awards) confirm this older paper. The article text was not returned by the available endpoints. | No mathematical theorem from the inaccessible article is used. Its existence is relevant to checking broad claims about the history of extensions beyond squarefree odd parts, but metadata is not a proof of its applicability to \(5^e\). |

The exact formulas in the following sections establish the harmonic-mean obstruction without relying on any inaccessible text. Search results about **exponential unitary** perfect numbers were not transferred to this problem: that theory uses a different divisor function.

The Hargrave Zenodo record `24734755` again did not return a readable primary text. No new-version theorem or formal-checking claim is made from news summaries. The previously audited Subbarao–Warren, Graham, and Maciejewski scopes are unchanged; this note does not repeat their general literature summary.

## 2. Exact harmonic means: what fixing e does and does not fix

Assume positive \(a,e\) and the full exact balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p, \tag{E}
\]

where \(P\) is a finite set of distinct primes outside \(\{2,5\}\). Put

\[
n=2^a5^e\prod_{p\in P}p,
\quad m=n/2^a,
\quad k=|P|,
\quad d=a-k.
\]

For \(p\in P\), set

\[
h(p)=v_2(p+1),\qquad w(p)=v_5(p+1),
\qquad c=v_5(2^a+1).
\]

Ordinary valuations and the distinguished valuations give

\[
H(P)=\sum h(p)=a,
\quad c+W(P)=c+\sum w(p)=e,
\quad d=\sum_{p\in P}(h(p)-1)\ge0. \tag{1}
\]

For any positive integer \(z\), the rational unitary harmonic mean is

\[
\mathcal U(z)=\frac{z\,2^{\omega(z)}}{\sigma^*(z)}.
\]

It is a unitary harmonic number only when this rational value is an integer.

### Proposition 2.1

Every exact (E) satisfies

\[
\boxed{\mathcal U(n)=2^{k+1},
\qquad
\mathcal U(m)=\frac{2^a+1}{2^d}.} \tag{2}
\]

The reduced denominator of \(\mathcal U(m)\) is exactly \(2^d\).

**Proof.** The integer \(n\) has \(k+2\) distinct prime factors and \(\sigma^*(n)=2n\), proving the first formula. By multiplicativity and (E),

\[
\sigma^*(m)=\frac{2^{a+1}m}{2^a+1}.
\]

Since \(\omega(m)=k+1\),

\[
\mathcal U(m)
=\frac{m2^{k+1}}{2^{a+1}m/(2^a+1)}
=\frac{2^a+1}{2^{a-k}}.
\]

The numerator is odd, so no factor of 2 cancels. \(\square\)

Thus fixing \(e\) does not make \(\mathcal U(n)\) constant. Removing the binary component does not produce a unitary harmonic integer unless the additional condition \(d=0\) holds.

### Proposition 2.2: the odd part is not unitary harmonic on the literal H2 domain

Under the literal H2 conditions,

\[
d\ge
\begin{cases}
1,& e\text{ odd},\\
2,& e\equiv2\pmod4,\\
3,& e\equiv4\pmod8.
\end{cases} \tag{3}
\]

These three cases exhaust the target because \(8\nmid e\). Hence \(\mathcal U(m)\) is never an integer on this domain.

**Proof.** For odd \(e\), \(3\mid5^e+1\), so ordinary closure forces \(3\in P\). Its row has \(h(3)=2\), contributing 1 to the sum defining \(d\).

If \(e\equiv2\pmod4\), then \(e/2\) is odd and \(5^2+1=2\cdot13\) divides \(5^e+1\). The ordinary rows \(13+1=2\cdot7\) and \(7+1=2^3\) force \(7\in P\), with \(h(7)-1=2\).

If \(e\equiv4\pmod8\), the odd-quotient divisibility \(5^4+1\mid5^e+1\) supplies the chain

\[
313+1=2\cdot157,
\qquad157+1=2\cdot79,
\qquad79+1=2^4\cdot5.
\]

Thus \(h(79)-1=3\). All these labels are ordinary primes. Every other summand \(h(p)-1\) is nonnegative, proving (3). Equation (2) finishes the assertion. \(\square\)

The forced chains themselves were already used in earlier source-phase arguments; their use here identifies the exact denominator and the failed harmonic-number hypothesis. It is not a new exclusion of a value of \(e\).

## 3. One exact count combining leaves and internal exceptions

Let \(C(p)\) denote the set of ordinary prime factors of \(p+1\). Exact supply makes its factorization squarefree outside 2 and 5, so

\[
p+1=M(p)\prod_{q\in C(p)}q,
\qquad M(p)=2^{h(p)}5^{w(p)}.
\]

Use the actual counts from the live upstream forest reduction:

\[
L=|\{p\in P:C(p)=\varnothing\}|,
\]

\[
J=|\{p\in P:C(p)\ne\varnothing,\ M(p)\ne2\}|.
\]

Define instead the single count

\[
T=|\{p\in P:M(p)\ne2\}|.
\]

This letter \(T\) is used **only in this section and below for the row count**; it is not the earlier phase ratio \(5^X/2^Y\).

### Proposition 3.1

Every exact (E) satisfies

\[
\boxed{T=L+J\le d+e-c.} \tag{4}
\]

**Proof.** A leaf has \(p+1=M(p)\). Since \(p\ge3\), this multiplier is at least 4 and cannot equal 2. Thus the rows counted by \(T\) partition exactly into all leaves and the internal exceptions, proving the equality. For any row with \(M(p)\ne2\), the nonnegative integer

\[
(h(p)-1)+w(p)
\]

is at least one; otherwise \(h=1,w=0\) and \(M=2\). Sum this indicator inequality and use (1). \(\square\)

### Proposition 3.2: a uniform explicit consequence of bounded T

For a nonnegative integer \(B\), define

\[
\mathcal C(x)=x2^x,
\quad b_0=2,
\quad b_{i+1}=64(B+1)\mathcal C(b_i)^{2\mathcal C(b_i)},
\]

and

\[
\boxed{\mathcal A(B)=2\mathcal C(b_{2B})^2+4.} \tag{5}
\]

Then every exact (E) with \(T\le B\) satisfies

\[
\max(a,e)\le\mathcal A(B). \tag{6}
\]

**Dependency.** This is a corollary of the existing `ForestCore.bounded_complexity` theorem and its explicit recurrence, source blob `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6`, saved as `assigned_h2_live_R2.lean`. No new S-unit theorem or analytic input is introduced.

**Proof.** Fix one actual solution and its actual leaf count \(L\). Equation (4) gives \(L\le B\) and \(J\le B-L\). Apply the inherited theorem with parameters \(L_0=L\) and \(J_0=B-L\). It uses

\[
N=2L_0+J_0=B+L\le2B,
\]

\[
z_0=2,
\quad z_{i+1}=64(L+1)\mathcal C(z_i)^{2\mathcal C(z_i)},
\]

and bounds \(\max(a,e)\) by \(2\mathcal C(z_N)^2+4\). The integer functions \(\mathcal C(x)\) and \(\mathcal C(x)^{2\mathcal C(x)}\) increase for \(x\ge2\). Since \(L+1\le B+1\), induction gives \(z_i\le b_i\). The sequence \(b_i\) also increases, so \(z_N\le b_{2B}\). Substituting proves (6). \(\square\)

As a consequence, the exact H2 assertion is equivalent to

\[
\exists B\ \forall n\in\mathcal H,
\quad |\{p\in P(n):M(p)\ne2\}|\le B. \tag{7}
\]

The forward implication uses \(T\le|P|\le a\). The reverse implication is (6). This refines the ordinary-support count formulation by allowing arbitrarily many multiplier-two rows before the inherited finite-chain theorem is applied. It does not prove the uniform bound in (7).

Equation (4) also proves the complete conditional statement

\[
e\le E_0, d\le D_0
\quad\Longrightarrow\quad
\max(a,e)\le\mathcal A(E_0+D_0). \tag{8}
\]

Thus bounded five-exponent and bounded denominator exponent of the odd harmonic mean suffice for finiteness. Fixing the five-exponent alone does not bound that denominator exponent.

## 4. Exactly which pure rows would have to proliferate

Define the charged and uncharged exceptional-row counts

\[
R=|\{p\in P:w(p)>0\}|,
\qquad
Q=|\{p\in P:w(p)=0,\ h(p)\ge2\}|.
\]

Then

\[
\boxed{T=R+Q,\qquad R\le e-c.} \tag{9}
\]

Consequently a uniform bound \(e\le E_0\), \(Q\le Q_0\) implies

\[
\max(a,e)\le\mathcal A(E_0+Q_0). \tag{10}
\]

In any exact family with bounded \(e\) and \(a\to\infty\), both \(T\) and \(Q\) must tend to infinity. For otherwise some infinite subsequence would have bounded \(Q\), and (10) would bound \(a\) there. In particular, merely adding uncharged multiplier-two rows cannot account for such divergence.

### Proposition 4.1: inherited bound of three even-height pure rows

The exception mechanism is **inherited**, not a new parity lemma. The even-source reviewer recovered `Reports/weighted-forest-alphabet-20261205/PROOF.md`, commit `9b84d2f593b5f5045d41ec36a37db046d9d52a8c`, blob `390d0e073bf6ae19d4dfa6351c71ed7bbe026b6f`, in the cached research ledger. That record states the per-tree version; global unique supply of 3 gives the same bound over the complete support. The original file was not newly fetched by this reviewer. The short independent proof below makes that scope explicit and the final necessary-growth corollary self-contained.

In every exact (E), at most three vertices satisfy

\[
w(p)=0\quad\text{and}\quad h(p)\text{ even}.
\]

If \(a\) or \(e\) is odd, at most one vertex does: the only possible exception is \(p=3\).

**Proof.** There is at most one vertex \(q\in P\) with \(q\equiv2\pmod3\). Every such vertex supplies 3 through its successor, and two such rows would give 3-adic valuation at least two on the left of (E), whereas the right has valuation at most one. If no such vertex exists, all labels other than 3 are 1 modulo 3.

If \(q\) exists, let \(r\) be its unique ordinary parent, if it has one. Unique supply guarantees at most one such parent. For a vertex \(p\notin\{3,q,r\}\), its own residue is 1 modulo 3. Its children include neither 3 (only \(q\) can supply 3 through a row) nor \(q\) (only \(r\) can supply \(q\) through a row). All its ordinary children are therefore 1 modulo 3. If moreover \(w(p)=0\), reduction of the exact row equation modulo 3 gives

\[
2\equiv p+1\equiv2^{h(p)}\pmod3,
\]

so \(h(p)\) is odd. This proves the bound of three.

If either source exponent is odd, its source supplies 3 directly. Unique supply then prohibits any ordinary row supplying 3, so \(q\) and its possible parent \(r\) do not exist. The same argument leaves only \(p=3\). \(\square\)

Let

\[
Q_7=|\{p\in P:w(p)=0,\ p\equiv7\pmod8\}|.
\]

An odd prime has \(h(p)\ge3\) exactly when it is 7 modulo 8. The other rows counted by \(Q\) have \(h(p)=2\); Proposition 4.1 bounds their number by three. Thus

\[
Q\le Q_7+3,
\]

and the explicit sufficient bound can be sharpened in form to

\[
e\le E_0, Q_7\le B_7
\quad\Longrightarrow\quad
\max(a,e)\le\mathcal A(E_0+B_7+3). \tag{11}
\]

For the subdomain where \(a\) or \(e\) is odd, replace 3 by 1. Thus a hypothetical bounded-e divergent family must contain unboundedly many uncharged primes 7 modulo 8. No upper bound on their number has been proved here. The result is compatible with unbounded leaves, branching, and incomparable supports.

## 5. Interface review for further Fermat-level exclusions

The root's additional branch calculations use the following general argument. It is valid without an assumed upper bound on \(a\).

Let \(r\ge0\), let \(p\ne2,5\) be prime, and suppose

\[
p\mid2^{2^r}+1.
\]

For every \(a\) with \(v_2(a)=r\), write \(a=2^r u\) with odd \(u\). Then

\[
2^a\equiv(-1)^u\equiv-1\pmod p,
\]

so (E) forces \(p\in P\). If a verified finite portion of the ordinary closure of \(p+1\) supplies an ordinary prime twice, the corresponding valuation of the left side of (E) is at least two, while its right-side valuation is exactly one. This excludes the entire stratum \(v_2(a)=r\).

Sufficient witnesses include \(q^2\mid p+1\) for an ordinary prime \(q\), or distinct forced rows whose successors both contain \(q\). A partial factorization suffices: only the prime labels and divisibilities used by the contradiction need certification. Distinguished prime 5 must not be treated as ordinary.

For a Proth certificate \(p=k2^s+1\), the hypotheses that \(k\) is positive odd and \(k<2^s\) are essential, as is the exact congruence \(b^{(p-1)/2}\equiv-1\pmod p\). A modular Fermat-factor test alone proves divisibility, not primality. Each published exclusion must retain its certificate and identify whether it was already present in the archived 36–275-level work.

This general propagation lemma was then applied to the frozen 47-case certificate file, SHA-256 `110fe979efd08ff9b8a8bfa8668ee81887b7cfa0e853b2bd03971873bd06901c`. An independent Node/BigInt implementation, written from the data without reading the Python verifier, verified all 100 prime proofs, 48 source-root occurrences, 47 ordinary edges, and all terminal contradictions. The separate `INDEPENDENT_REVIEW.md` records that finite verification and the precise scope of the general argument. No unlisted level or upper bound on either exponent follows.

## 6. Status

The harmonic-mean formulas and the row-count identities are elementary exact statements. The uniform bound (5) is an explicit corollary of the previously proved forest-complexity implication. The inherited modulo-3 count lemma is independent of the extra H2 congruences and applies to every positive exact balance (E); it is not counted as new work.

These deductions reduce the fixed-e obstruction to a precise remaining count, but do not bound that count. The targeted primary-source check supplies no theorem proving it. H2 and the general Erdős problem remain unproved by this continuation.
