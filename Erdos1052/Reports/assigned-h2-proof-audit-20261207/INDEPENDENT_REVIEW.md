# Audit of the currently assigned H2 and its remaining quantifiers

2026-12-07 JST. Independent reviewer: `/root/continuation_audit`.

**Conclusion.** The exact assigned H2 is not proved by the sources audited here. The new rectangular reconstruction result is a valid conditional comparison theorem. The two live upstream descendants are reductions that still take their respective uniform bounds as hypotheses. An elementary, fully explicit equivalence identifies one sufficient and necessary missing assertion: a uniform upper bound on the number of ordinary primes on the entire literal H2 domain. The equivalence is classical in substance; it is not a new proof of that assertion.

This report checks definitions, theorem interfaces, arithmetic implications, and quantifier scope. It makes no archive-wide absence claim, no literature-priority claim, and no new Lean-checking claim.

## 1. Sources and exact target

The upstream head supplied and checked in this session is `b0e885d2487d6f824fbab8460b0bae887e1bb635` of `lefttosolve2/open-math-agents`.

| Local primary source | Git blob |
|---|---|
| `assigned_h2_live_R3.lean` | `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8` |
| `assigned_h2_live_R1.lean` | `15d8d9ae762ee7d4d472a24b849e3a423ded2bfc` |
| `assigned_h2_live_R2.lean` | `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6` |
| `assigned_h2_signed_rectangle.md` | `f873b0b855dad11ba9142f9b9a2e4cf10f18975a` |
| `source-boundary-20261207/TARGET_H2.txt` | `b9ea54b770ec502f2dc5884bfa3e4178546b9985` |

All five local blob hashes were recomputed. After removing the source wrappers and surrounding whitespace, the saved target's complete `def H2` body is byte-identical to the live R3 body's `def H2`.

The assigned name is

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.

Let \(\mathcal H\) denote the set of natural numbers satisfying **all** its antecedents. The conclusion is exactly

\[
\exists A\in\mathbb N\quad\forall n\in\mathcal H,
\qquad v_2(n)\le A. \tag{H2}
\]

Its unique repeated odd prime is 5, and its five-exponent satisfies \(e\ge41\). The condition \(e\equiv1\pmod6\) is conditional on odd \(e\); even \(e\) remains in the domain. The dyadic exclusions, for positive \(a=v_2(n)\), leave

\[
v_2(a)\in\{0,1,20,24\}\cup\{33,34,\ldots\}.
\]

The original small congruence restrictions on \(a\), the excluded residues of \(e\), \(8\nmid e\), and the three large forbidden divisors of \(e\) are also retained. Consequently a theorem only for odd \(e\), only for \(a\equiv2\pmod4\), or only for bounded transfer is not the literal assigned result.

For \(n\in\mathcal H\), the full ordinary support is

\[
P=\{p:p\mid n,\ p\text{ prime},\ p\notin\{2,5\}\}.
\]

Every such prime has exponent one. Since unitary perfect numbers in this domain are positive and even, \(a,e\ge1\), and exact balance is

\[
n=2^a5^e\prod_{p\in P}p,
\qquad
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

This is the support extracted in the live R2 theorem `exact_balance_of_unitaryPerfect`; it is not an arbitrarily selected subset.

## 2. A self-contained equivalent missing bound

Define \(h(p)=v_2(p+1)\). Taking 2-adic valuations in (E), using \(v_2(5^e+1)=1\), gives

\[
\sum_{p\in P}h(p)=a.
\]

Since \(h(p)\ge1\) for every ordinary prime,

\[
|P|\le a. \tag{1}
\]

Thus H2 immediately implies a uniform bound on \(|P|\). The converse has the following explicit elementary proof.

### Proposition

If \(K\in\mathbb N\) satisfies \(|P|\le K\) for every \(n\in\mathcal H\), then H2 holds with

\[
\boxed{A=(K+2)\bigl(2^{K+2}-1\bigr).} \tag{2}
\]

### Proof

For an arbitrary unitary perfect integer \(n\), list its \(k\) distinct prime-power blocks in increasing order as

\[
2\le x_1\le x_2\le\cdots\le x_k,
\qquad
\prod_{j=1}^k\left(1+\frac1{x_j}\right)=2.
\]

Set

\[
B_i=\prod_{j=1}^i x_j,
\qquad
F_i=\prod_{j=1}^i\left(1+\frac1{x_j}\right),
\qquad B_0=F_0=1.
\]

For \(0\le i<k\), the remaining factors are all greater than one, so \(F_i<2\). The denominator of \(F_i\) divides the positive integer \(B_i\); hence

\[
2-F_i\ge\frac1{B_i}. \tag{3}
\]

The telescoping identity and the ordered labels give

\[
2-F_i
=\sum_{j=i+1}^k\frac{F_{j-1}}{x_j}
<\frac{2(k-i)}{x_{i+1}}.
\]

Combining this with (3), and weakening strict inequalities when convenient,

\[
x_{i+1}\le2(k-i)B_i\le2kB_i,
\qquad B_{i+1}\le2kB_i^2.
\]

Induction from \(B_0=1\) yields

\[
n=B_k\le(2k)^{2^k-1}.
\]

In the H2 domain \(k=|P|+2\ge2\). For \(k\ge2\), \(2k\le2^k\), and therefore

\[
2^a\le n\le2^{k(2^k-1)}.
\]

Thus \(a\le k(2^k-1)\). The latter function increases on the nonnegative integers. Substituting \(k\le K+2\) proves (2). \(\square\)

Consequently,

\[
\boxed{\text{H2}\iff
\exists K\in\mathbb N\ \forall n\in\mathcal H,
\quad |P(n)|\le K.} \tag{4}
\]

There is no parity or transfer assumption hidden in (4). The proof works on the full target domain. It is a quantitative reconstruction of the classical fixed-number-of-prime-factors finiteness principle, not a bound on that number. In particular, (1) cannot be substituted for the hypothesis of the proposition: doing so would make the putative constant depend on the unknown \(a\) itself.

## 3. The live descendants do not discharge the missing quantifiers

### 3.1 Parity descendant R1

The live R1 separates the parity of \(e\). For odd \(e\), exact supply forces \(a\equiv2\pmod4\), and additional factor-chain exclusions strengthen both exponent filters. Its `H1` still asserts a uniform upper bound on \(a\) in that strengthened odd-e branch. Its `H2` asserts the corresponding uniform bound in the even-e branch, with the original applicable filters. Its final theorem has type

`H1 → H2 → parent.H2`.

The maximum of the two hypothesized bounds is a valid parent bound. This is a correct parity reduction; neither uniform-bound hypothesis is proved by that implication.

### 3.2 Forest-complexity descendant R2

For each ordinary vertex define

\[
C(p)=\{q:q\mid p+1,\ q\text{ prime},\ q\notin\{2,5\}\},
\qquad
M(p)=2^{v_2(p+1)}5^{v_5(p+1)}.
\]

The descendant asks for

\[
\exists L_0\ \forall n\in\mathcal H,
\quad |\{p\in P:C(p)=\varnothing\}|\le L_0,
\]

and

\[
\forall L_0\ \exists K_0\ \forall n\in\mathcal H,
\quad \bigl[\#\text{leaves}\le L_0\bigr]
\Longrightarrow
|\{p\in P:C(p)\ne\varnothing,\ M(p)\ne2\}|\le K_0.
\]

Its `bounded_complexity` theorem bounds \(\max(a,e)\) once both **actual counts** are bounded. Its final `main` takes the two displayed assertions as hypotheses. The normalization and final application retain the entire parent H2 domain, including even \(e\).

The formal core supplies a conditional finite bound through critical vertices, finite pure multiplier-two chains, reciprocal tails, and rational gaps. This report verifies that interface and the final quantifiers, not a new local compilation of the 64-kilobyte Lean source.

A five-charge bound counts vertices with \(v_5(p+1)>0\). It does not by itself count leaves with \(v_5(p+1)=0\), nor internal vertices with \(v_5(p+1)=0\) and \(v_2(p+1)>1\). Those are present in the actual definitions. Replacing `M(p) ≠ 2` by “positive five-charge” would therefore change the second descendant hypothesis.

## 4. Review of signed rectangular reconstruction

The complete new manuscript `assigned_h2_signed_rectangle.md` was read. Its elementary interface claims pass this review.

For two exact endpoints, the sorted signed edit product is

\[
f=\frac{F(P'\setminus P)}{F(P\setminus P')}
=R_2R_5,
\qquad
R_b=\frac{1+b^{-n}}{1+b^{-n'}}.
\]

Every partial signed product lies below 2, since each endpoint abundance is below 2. For the prefix lemma, \(\prod(p_i+1)\) is an upper bound for a reduced denominator; it need not itself be a multiple of that denominator. The claimed rational gap remains valid with the upper bound. The signed telescoping estimate correctly includes negative steps.

Failure of a stated separation inequality forces a nonempty proper prefix equal to \(R_2\) or \(R_5\). Toggling that prefix and its complement reconstructs exact solutions at \((a',e)\) and \((a,e')\). The remaining literal H2 predicates separate into predicates on \(a\) and on \(e\), so both new triples retain those predicates. Ordinary unique supply then gives the claimed source-colour rigidity and common transfer for a full rectangle.

This is not a contradiction: in a fixed transfer class the four reconstructed solutions are allowed by the theorem. The theorem neither bounds the number of genuine edits nor proves that such a fixed-transfer rectangle is impossible.

For a bound \(k=|P\triangle P'|\le K\), the displayed quantitative consequences are relative comparisons between source sizes. They do not upper-bound either source size absolutely. The separate small-label estimate requires both bounded edit count and a bounded genuinely changed label to bound the smaller source exponent.

### 4.1 The two exact quantifier hazards

First, an assertion about endpoints that minimize \(a\) at their own \(e\) is not an assertion about every endpoint with that \(e\). Bounding all minima still requires a theorem controlling the rest of each fibre before it can establish H2.

Second, a bound on adjacent edit counts in a selected sequence is not a uniform bound on the ordinary count of the sequence. Successively adjoining or replacing a bounded number of elements can produce unbounded support size in an abstract set family. No such family is asserted to consist of exact H2 solutions; the point is that the inference between these two count statements is not logical.

### 4.2 Independent check of the accompanying unbounded-transfer consequence

The new `assigned_h2_unbounded.md` combines the rectangle theorem with the inherited joint-charge-elimination statement, source blob `9461db07137f07b5d93248f96fab2351f4b233a0`. Its new implication is valid **conditional on that inherited analytic theorem**.

Write \(A=a\log2\), \(E=e\log5\), and let \(M\) be the maximum of the four source logarithms. Marking at most \(K\) lost rows in a largest old five-source forest gives

\[
\epsilon_K E\le A+E',
\]

because common rows have intrinsic charges bounded by the old total dyadic charge and the new total five-charge. For a largest old binary source the counterpart is

\[
\epsilon_K A\le A'+E.
\]

Changed transfer excludes a rectangle and forces both source exponents to change. The rectangle inequalities then imply that some endpoint has both source logarithms at least

\[
\delta_KM,\qquad
\delta_K=\frac{\epsilon_K}{4\,2^K},
\]

once \(M\) exceeds the inherited thresholds and \(4C_K/\epsilon_K\). All four choices of the largest source are covered by interchanging sources or endpoints. No agreement of source colours for common rows is needed.

The same note correctly proves that if the actual edit count satisfies \(k\ge\min(a,a')+3\), both rectangular separation inequalities are already automatic from the inherited estimate \(e<a2^{a+1}\). The unconditional substitute \(K=a+a'\) therefore makes these inequalities vacuous on the H2 domain. This identifies a concrete obstruction to using the row budget as the missing edit control.

This interface review is not a new proof or formal verification of the Grieve–Wang-dependent joint-charge-elimination theorem. The balanced-endpoint consequence remains a bounded-edit statement and leaves arbitrary large-edit families untouched.

## 5. Primary literature applicability

The following primary statements were checked against the requested implication.

1. **M. V. Subbarao and L. J. Warren, “Unitary Perfect Numbers,” Canadian Mathematical Bulletin 9 (1966), 147–153, DOI 10.4153/CMB-1966-018-4.** Theorem 3 fixes the exponent of 2. Theorem 4 fixes the total number of distinct primes. Neither theorem fixes only the exponent of 5 or only the number of repeated odd primes. The count-bound equivalence in section 2 explains exactly why Theorem 4 needs additional uniform information here. Primary PDF: <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf>.

2. **S. W. Graham, “Unitary Perfect Numbers with Squarefree Odd Part,” Fibonacci Quarterly 27 (1989), 317–322.** The classification assumes a squarefree odd part. Here \(5^e\) with \(e\ge41\) violates that hypothesis. It cannot be reapplied after informally “removing” \(5^e\), because the remaining integer need not be unitary perfect. Primary scan: <https://www.fq.math.ca/Scanned/27-4/graham.pdf>.

3. **N. Grieve and J. T.-Y. Wang, “Greatest common divisors with moving targets and consequences for linear recurrence sequences,” Transactions of the AMS 373 (2020), 8095–8126, DOI 10.1090/tran/8220; arXiv:1902.09109v2.** The moving-target theorem requires the stated coprimality, degree, coefficient-height, and exceptional-character controls. The earlier fixed-e audit shows that the proposed same-base shifted sources are proportional, with a large exact common divisor. That attempted application fails coprimality, rather than proving fixed-e finiteness. Primary full text: <https://arxiv.org/pdf/1902.09109>.

4. **Tom Maciejewski, “Bounded-box reductions in the Subbarao–Warren problem for unitary perfect numbers,” arXiv:2605.20475v2.** The bounded boxes and frontiers do not supply an unconditional cap on the varying ordinary support or on its full dependency-forest complexity. Primary preprint: <https://arxiv.org/abs/2605.20475>.

A fresh search also located Takeshi Goto's 2007 paper, “Upper Bounds for Unitary Perfect Numbers and Unitary Harmonic Numbers,” Rocky Mountain Journal of Mathematics 37(5), 1557–1576, DOI 10.1216/rmjm/1194275935, confirmed on the author's publication page <https://www.ma.noda.tus.ac.jp/u/tg/html/list-e.html>. The publisher text was blocked by an additional security check in this session. No sharper bound reported by secondary indexes is used here; the proof in section 2 is self-contained. The existence of such fixed-prime-count bounds does not establish a uniform prime-count cap.

For an S-unit equation theorem, the prime set or finite rank must be controlled in the application. Here ordinary labels and the total number of rows can vary. Fixing \(e\) freezes the five-source forest; it does not by itself freeze all binary ordinary labels, their root orders, or the number of pure rows. A finiteness theorem for a fixed list of variables or a fixed-rank unit group therefore cannot be invoked before supplying the corresponding uniform hypothesis. No theorem verified in this audit supplies that missing step.

## 6. Equivalent remaining tasks and final status

The inherited transfer formulas give \(2X\le a\), and a bound on \(X\) gives a bound on \(e\). Thus an alternative exact split of H2 is the conjunction of

\[
\exists K\ \forall n\in\mathcal H,\quad X(n)\le K,
\]

and

\[
\forall K\ \exists A_K\ \forall n\in\mathcal H,
\quad X(n)\le K\Longrightarrow a(n)\le A_K.
\]

H2 implies both statements; the two statements together imply H2. The arbitrary fixed-e/incomparable case lies in the second assertion, and unrestricted transfer lies in the first. Bounds for nested families, bounded edits, fixed signed phases, or prescribed finite ranges do not eliminate those quantifiers.

The most concrete elementary completion target identified by this review remains (4): prove a uniform ordinary-support count on the **complete** H2 domain. The live R2 offers a more structural sufficient route through leaf and internal-exception counts. Neither count hypothesis has been supplied by the reviewed papers or reductions. A complete H2 proof would have to add a theorem resolving one of these missing uniform bounds; no value of the absolute H2 constant can honestly be declared from the present results.

## 7. Verification limits

The review compared the exact target body, recomputed source hashes, checked the complete signed-rectangle manuscript, inspected both descendant statements and their final applications, and independently proved the elementary count-cap implication. It did not run Lean or claim to reconstruct every formal proof step in R2.

Repository-wide descendant enumeration was not completed: attempted flat inventories failed, followed by a GitHub rate-limit response. Further GitHub calls were stopped. A missing single expected proof path or an incomplete search result is not evidence that no proof exists anywhere in the repository. The conclusion of this audit is specifically that the **sources actually read** do not discharge the assigned H2's uniform-bound hypotheses.

## 8. Final manuscript review

The complete root `assigned-h2-proof-audit-20261207/PROOF.md` and its Japanese `README.md` were independently read after the above audit. The reviewed exact versions are:

| Manuscript | Bytes | Git blob | SHA-256 |
|---|---:|---|---|
| Root `PROOF.md` | 15419 | `f9103ccd7160f74fbea581a05acc5ccec20d5db8` | `f69a81bc4672adce2a31076aaebea07dc481db42c55922c5c9b0c7f2cb660493` |
| Root `README.md` | 7580 | `752fadff728893db5a8325ae7819f3775734e326` | `ace6fbe5a8642115eeaadd3588a7465aee1c596587399a1aea07938b7d0e45c5` |
| `assigned_h2_unbounded.md` | 10484 | `0a59b4e7c62a0b19ea48de90acdfdace0d118555` | `95b3530c7859fa998f35fd864c2fd5b52cedf2babac720c43c73f3097dac6918` |
| `assigned_h2_bounded.md` | 10581 | `f9151fac3186ece3dfb72c1c864b3086d6b4c4b3` | `316fa73e7af87b28345ee958ca1a40a41a1b543f0c8c5307e0b3e8bf1f7bdbb0` |

**Accepted in the stated scopes.** The root proof correctly handles positivity and evenness, extracts the full ordinary support, proves the count-cap equivalence, derives the intrinsic forest signatures, and identifies the fixed-e proportionality obstruction. Its split into a universal transfer cap and pointwise fixed-e finite bounds is equivalent to H2 relative to the explicitly inherited five-side bound. Its R2 recurrence and the two unproved count hypotheses match the live source's interface. The Japanese account preserves these distinctions and explicitly disclaims a completed H2 proof or formal verification.

The complete bounded-case note was also read. For odd indices its transport formula

\[
A_g^\eta\mid A_{gr}^{\eta\chi(r)},
\quad A_s^\epsilon=2^s+\epsilon2^{(s+1)/2}+1,
\quad \chi(r)=(-1)^{(r^2-1)/8},
\]

follows by checking the four odd residues modulo 8, with \(x^2=-1\), \(y^2=2x\), and \(x+\eta y+1=0\) modulo \(A_g^\eta\). The two coprime factors of \(2^{2g}+1\), together with the usual plus-power gcd identity, then prove the exact signed gcd formula, including valuations. Complete multiplicativity of \(\chi\) yields the claimed canonical B/B, C/C, and B/C gcd identities. These are arithmetic identities, not finiteness statements.

Independent exact arithmetic confirmed that \(19213,739,37,19,13,7,1601\) are prime, that

\[
2^{6404}\equiv1,\quad2^{3202}\equiv-1,\quad2^4\not\equiv1
\pmod{19213},
\]

and that \(2^{1601}+2^{801}+1\equiv0\pmod{19213}\). Since \(6404=4\cdot1601\), these congruences establish order 6404. All displayed successor factorizations of the six-vertex component are exact, with total five-charge 2. The residue of \(2^{3202}+1\) modulo 13 is 11, so 13 is an internal descendant there without being a root of that binary source. This verifies the local counterexample to hereditary canonical source colour; it does not establish a complete E pair or an H2 candidate. The note makes this limitation explicit.

A minor editorial correction was requested and applied in the bounded-case note: individual **ray limits**, rather than the rational finite abundance factors, are the objects to which its final irrationality discussion refers. The corrected sentence was reread. No substantive mathematical objection was found in its restricted signed gcd or local-component claims.
