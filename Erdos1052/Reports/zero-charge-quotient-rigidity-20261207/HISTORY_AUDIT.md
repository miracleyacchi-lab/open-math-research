# Leaf return and pure odd quotients — targeted historical audit

Date: 2026-12-07 JST. Reviewer: historical-audit subagent. This audit was prepared for the root agent's continuation and is archived here by the root with the integrated report.

## 0. Scope and result

The fixed repository snapshot is **cfb13a6736fcb84e78910593e96aa79109a06ba4**, with Erdős ledger blob **3b4d37c0e312561d0ac3c9b1b2e880a40f0fc930**. The current continuation fetched, read in full, and locally Git-blob-verified the **29 originals LR01–LR29**, totaling **272,185 bytes**. It also re-read the previously saved signed-charge-cores original, **18,821 bytes**, blob **401c64b533396744af226521780a36efbc7d22c3**, for the final multiplicity-priority check. The latter is a continuity reference, not a thirtieth fresh fetch. Relevant ledger entries were searched and compared; **this is not a new full reading or reproof of the whole ledger or archive**.

No historical programs, old finite certificates, Lean declarations, or external analytic proofs were rerun by this reviewer. Mathematical claims below are separated into proof-level readings of these originals, present deductions reviewed from the candidate arguments, and inherited external theorems.

The main decisions are:

1. The proposed individual source-row half-height bounds, their accumulated-ancestor versions, the universal pure-forest bound \(F<2\), and the 3-free pure-forest gap are already proved in stronger or equally general forms. They must be credited as prior results.
2. The local quotient condition \(W(Q)=0\) is stronger than having pure ordinary rows: it also excludes direct source factors of 5. This distinction is essential throughout.
3. The new all-branching \(m=1\) classification is not the old one-path classification. Its four-case proof combines existing pure-path envelopes with additional local case analysis. No identical all-forest statement was found in the targeted originals.
4. The \(m=2\) classification is a corollary of Graham's squarefree-odd-part classification, by a direct bridge to exact \(E(2t,1)\). Its elementary proof is a reproof.
5. For general \(m\), the useful difference is a **standalone ordinary-admissible quotient theorem**, with no denominator-source admissibility, no completion to \(E\), no second-source condition, and no independent \(F<2\) hypothesis. Most of its mechanism is already in divisibility-transfer M1/M2. The explicit \(b=4\) envelope fills a boundary not covered by that report's high-dyadic M2.
6. The resulting chain and packet-charge inequalities extend prior mechanisms to local quotients. The function \(C(u)\), its combinatorial counting formula, the mandatory-leaf/parent obstruction, and the alternating no-two-pure-layer mechanism are not new.
7. A coefficient-one bound for the odd part of the binary exponent is already known in the odd-\(e\) H2 branch: the signed-charge-cores original proves \(\Omega(s)\le X-4\). The new elementary all-parity bounds must not be presented as improving that branch or as superseding the stronger asymptotic divisor-count bounds.

The all-\(m\) statement is a necessary-shape theorem and a bound on the number of possible successors of a fixed baseline. It does not prove existence or nonexistence of every remaining high-dyadic candidate, and it gives no uniform bound for the original H2.

## 1. Definitions and the precise local setting

An ordinary prime is a prime outside \(\{2,5\}\). For an odd positive integer \(T\), let \(\mathcal C(T)\) be its intrinsic complete ordinary closure: begin with the ordinary prime factors of \(T\), and repeatedly adjoin every ordinary prime factor of \(p+1\). Labels decrease along descendant edges, so this closure is finite.

The local condition used here is

\[
v_q(T)+\sum_{p\in\mathcal C(T)}v_q(p+1)=1
\quad(q\in\mathcal C(T)).
\]

It ensures that every ordinary source exponent and row exponent is one and that each ordinary vertex has exactly one incoming supplier. Thus the closure is a complete forest with disjoint rooted components. Define

\[
H(T)=\sum_{\mathcal C(T)}v_2(p+1),\qquad
W(T)=v_5(T)+\sum_{\mathcal C(T)}v_5(p+1),\qquad
F(T)=\prod_{\mathcal C(T)}\frac{p+1}{p}.
\]

Cancellation gives

\[
T F(T)=2^{H(T)}5^{W(T)}.
\]

A **pure quotient** means \(W(T)=0\), including \(v_5(T)=0\). Pure rows alone do not suffice. If a product \(T_1\cdots T_r\) is ordinary-admissible, the ordinary root sets and complete descendant forests of the factors are disjoint, and their full charges, including the direct 5-valuations, add. This is the justification for the prime-factor-chain arguments; it is not an assumption that arbitrary independent forests can be joined.

For \(m\ge1\) and odd \(t>1\), write

\[
Q_m(t)=\frac{2^{mt}+1}{2^m+1}.
\]

The old universal pure-forest theorem [LR25] supplies \(F(Q_m(t))<2\) automatically when the quotient is pure and ordinary-admissible. Since

\[
2^{m(t-1)-1}<Q_m(t)<2^{m(t-1)},
\]

the exact identity forces

\[
H(Q_m(t))=m(t-1),\qquad
F(Q_m(t))=\frac{1+2^{-m}}{1+2^{-mt}}.
\tag{1}
\]

No full-source equation or compatibility with \(2^m+1\) enters this normalization. Every leaf is a Mersenne prime \(2^h-1\), and (1) implies \(h>m\).

For comparison, exact \(E\) is

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p.
\]

Its binary charge is \(X=v_5(2^a+1)+\sum_{D_2}v_5(p+1)\), and \(H(D_2)=a-Y\) with \(Y=\lfloor\log_2 5^X\rfloor\). The local quotient statements do not require an exact \(E\) host. When invoking an old odd-\(e\) theorem, that restriction remains in force; H2 itself includes even \(e\).

## 2. Results rediscovered during this continuation

### 2.1 Individual marked rows and their ancestors

[LR12] already works in an arbitrary ordinary closure of a source integer, even allowing multiplicities and collisions. For binary source exponent \(a\ge7\), any marked ordinary row of own dyadic height \(h\) satisfies

\[
2h+1\le a.
\]

It also retains a mixed row product inequality, stronger than a bare half-height estimate. On the five side, a row with \(w>0\) satisfies \(2w+1\le e\).

[LR13] supplies the accumulated-ancestor inequalities

\[
2h+\sum_{\text{strict ancestors}}v_2(p+1)\le a+1,\qquad
2w+\sum_{\text{strict ancestors}}v_5(p+1)\le e,
\]

and stronger arbitrary-depth gaps. In the binary case, with \(d=a-2h\) and \(n=a-h\),

\[
n\le d^2+7d+11.
\]

[LR20] gives a signed-half refinement in its stated odd-\(e\), 3-free domain; it must not be transferred to all parities without its hypotheses. [LR23] deals with small gaps by prior finite certificates, which were read but not rerun.

These are directly applicable precedents for the proposed nested affine-constant argument. That argument is not a new route to a uniform exponent bound. At a fixed low leaf, \(h\) is fixed and \(a-2h\) grows with \(a\), so the old inequality does not itself obstruct a moving ancestor.

### 2.2 Universal pure-forest and 3-free gaps

[LR25] proves, by a selected-child path partition and local prime continuation envelopes,

\[
F\le C_{\rm pure}
=\frac{1180591620717411303424}
       {600933325557896522919}
<1.964597<2
\]

for every finite complete pure ordinary-prime forest with unique incoming supply. Although framed in a prefix report, this part of the proof uses only the local forest properties. Exact \(E\) is unnecessary. This is stronger than the initially proposed new bound.

The individual path envelopes used in that proof include

\[
E_3=\frac{1440}{967},\quad E_7=\frac{8192}{6583},\quad
E_{31}=\frac{8192}{7791},\quad E_{127}=\frac{8192}{8127},\quad
E_{8191}=\frac{4096}{4095},
\]

and the high-leaf tail \(49152/49151\).

[LR28, §2] explicitly states and proves, without exact \(E\), that every 3-free pure forest satisfies

\[
F\le U_0
=\frac{767725404160}{576249850323}<\frac43.
\]

Its path factors are \(45760/36771\), \(256/243\), \(64/63\), and \(3072/3071\). This exact rational \(U_0\) is prior work, not a newly computed universal cap. The current migrated file's blob is **9f6110a09862b31975533745b576d314a53f7820**. The older blob **337e14192100397bb40bacfb9515b8969cf0e82c** belongs to an earlier archived location/record and must not be substituted for the present immutable file.

The old large cap computations were not rerun in this historical audit. The present independent checker separately verifies rational combinations needed for the new case analysis; those should not be represented as a replay of the old certificate.

## 3. Pure quotient classification: exact differences from prior work

| Claim | Closest verified precedent | Audit classification |
|---|---|---|
| Pure \(Q_m(t)\) has (1) | [LR25] pure \(F<2\) and exact cancellation | Immediate local consequence of old lemmas. |
| \(m=1\), arbitrary branching: only \(t=3,5,7\) | [LR26] classifies one pure path; [LR25], [LR28] give path/forest caps | The new all-branching reduction is not present in those originals; it is an additional finite case analysis using their uniform caps. |
| \(m=2\): only \(t=3\) | Graham 1989 via the bridge below; also [LR26] one-path result | Prior classification consequence; elementary argument is a reproof. |
| Odd \(m\ge3\) impossible | [LR29, M1], with the same leaf-tail argument | Localization of a prior proof; no new mechanism. |
| \(m\equiv2\bmod4,\ m\ge6\) impossible | [LR29, M1], signed quotient ratios | Same argument with an unnecessary actual-host hypothesis removed. |
| High dyadic necessary shape \(m=2^kq^j,\ t=q\) | [LR29, M2], for two exact \(E\) hosts and \(k\ge3\) | Standalone quotient extension, plus \(k=2\) boundary and low-baseline completion. |
| At most one proper \(t\) for fixed \(m\ge2\) | [LR29, M2] at most one same-transfer actual successor in its domain | Stronger local scope, not a new divisor-chain mechanism. |
| All-baseline zero-budget joint packing at most one | Earlier low-leaf packing gives a much larger finite palette bound | Consequence of the local classification; for \(m=1\), all three candidates share leaf 3. |

### 3.1 Review of the \(m=1\) argument

The current independent note \(\texttt{leaf_return_pure.md}\) was read in full, including its later general-baseline appendix. The four-case structure is sound:

- (1) and [LR28] force leaf 3.
- Leaf 7 cannot coexist with 3 because \(32/21>3/2\).
- Follow the entire ancestor path from 3 and separate according to whether its first vertices are 11, 23, or neither, and whether 43 follows 11.
- Existing 31/127/high-leaf path caps bound the remaining forest even if it branches.
- The maximum of the four resulting rational envelopes is

\[
\frac{4294967296}{2867850279}<\frac{1024}{683},
\]

where \(1024/683\) is exactly (1) for \(t=11\).

Monotonicity excludes every odd \(t\ge11\); \(t=9\) has \(Q_1(9)=3^2\cdot19\), violating ordinary supply. The surviving closures are \(3\), \(11\to3\), and \(43\to11\to3\).

The old [LR26] theorem assumed a single path and total odd path cofactor \(D=1\). It cannot be cited as having already eliminated branching in this \(m=1\) statement. Conversely, the numerical envelopes, the 3-free gap, and the final pure path examples are not new.

### 3.2 The Graham bridge at \(m=2\)

For a pure admissible \(Q_2(t)\), (1) gives \(F<5/4\), so its closure excludes 3. Adjoin the separate leaf 3. Since

\[
2^{2t}+1=5Q_2(t),\quad Q_2(t)F=2^{2t-2},\quad 3+1=4,
\]

this is an exact balance \(E(2t,1)\). Its associated unitary perfect number has squarefree odd part. Graham's complete classification gives \(6,60,87360\); hence the proper quotient case is \(t=3\), with \(13\to7\). The empty \(t=1\) boundary corresponds to 60.

The literature agent confirmed the earlier primary-paper reading and theorem scope. This historical reviewer did not newly retrieve or read Graham's paper in this turn. Do not call the \(m=2\) classification new, and do not use this particular bridge for \(m=1\) or arbitrary \(m\).

### 3.3 The \(b=4\) boundary and the remaining high-dyadic candidate

Write \(m=bu\), \(b=2^k\ge4\), \(u\) odd. The quotient decomposes into the packets with \(d\mid ut\) and \(d\nmid u\). An even-radical packet would have normalized value \(R_d>1\), and pure cancellation would force

\[
F_d\ge\frac{2}{1+2^{-b}}\ge\frac{32}{17},
\]

whereas the whole pure quotient has \(F<1+2^{-m}\le17/16\). Thus no such packet can occur. If the multiplicity of \(q\) grows and some other prime \(r\) divides \(ut\), the new divisor \(q^{v_q(u)+1}r\) is a forbidden even-radical packet. Consequently \(u=q^j,\ t=q^\ell\).

The case \(j=0\) was already excluded for \(b\ge8\) by the old mandatory leaf and first-parent congruences. At \(b=4\), the proposed new boundary application of [LR25] is

\[
F\le
\frac{8192}{7791}\frac{8192}{8127}
\frac{4096}{4095}\frac{49152}{49151}
=\frac{4503599627370496}{4248038789094555}
<\frac{256}{241}.
\]

No 3 or 7 can occur, because all quotient labels exceed 16. But (1) is at least \(256/241\) for \(m=4,\ t\ge3\). Thus \(j\ge1\).

The old pure tripling/path obstruction removes \(q=3\), and the old alternating residue obstruction prevents two consecutive new prime-power layers. Therefore

\[
m=2^kq^j,\quad k\ge2,\ j\ge1,\ q\ge5\text{ prime},\qquad t=q
\]

is necessary. The known parity/residue filters on \(j,q\) remain. In particular \(mt\le m^2/4\) for a surviving \(m\ge3\) candidate.

**This is not an existence classification for those remaining candidates.** It determines at most one possible \(t\) for a fixed \(m\) and says that any actual example must have the displayed shape. The targeted originals do not settle whether all such shapes are impossible.

## 4. General-charge deductions and historical scope

Let \(Q_m(t)\) be ordinary-admissible, and now allow arbitrary full charge \(W\). Choose an ordered prime factorization \(t=q_1\cdots q_r\), with repetitions, so \(r=\Omega(t)\). Its consecutive quotients are factors of the same \(Q_m(t)\), have disjoint complete ordinary forests, and their nonnegative integer charges add to \(W\).

If two consecutive steps had charge zero, their product would be a pure quotient with composite multiplier \(q_iq_{i+1}\), contrary to the all-baseline pure theorem. Hence

\[
\Omega(t)\le2W+1.
\]

The sharper deductions are:

| Baseline or factor condition | Bound | Reason |
|---|---:|---|
| Odd \(m\ge3\), or \(m\equiv2\bmod4,\ m\ge6\) | \(\Omega(t)\le W\) | Every consecutive step has positive charge by old low-dyadic exclusions. |
| \(m=1\) or \(m=2\) | \(\Omega(t)\le W+1\) | At most the first step can be pure. |
| \(m=2^k,\ k\ge2\) | \(\Omega(t)\le2W\) | The first step is positive; zero steps cannot be consecutive. |
| \(4\mid m\) and \(\omega(\operatorname{oddpart}(mt))\ge2\) | \(\Omega(t)\le W\) | Order the first new distinct prime before repeat layers; every baseline/multiplier pair is then outside the pure shape. |

For \(m=2\), if \(t\) has a prime factor other than 3, place that prime first to obtain \(\Omega(t)\le W\). These are exact local deductions. Neither denominator-source admissibility nor a common \(X,e\) across actual solutions is needed.

### 4.1 The packet potential is old; the standalone scope is stronger

For \(b=2^k\ge8\), write \(m=bu\). The inherited potential is

\[
C(u)=
\frac{\prod_{q^j\parallel u}(1+j)+\prod_{q^j\parallel u}(1-j)}{2}
+\begin{cases}2^{\omega(u)-1},&u>1,\\0,&u=1.\end{cases}
\quad C(1)=1.
\]

It counts even-radical divisors and squarefree odd-radical divisors. [LR29, M4] already proves the actual-host budget \(X'-X\ge C(u')-C(u)\), with the stated high-dyadic/opposite-source assumptions, and gives its expanded \(\Omega\)-bound. That function and counting argument must retain their prior attribution.

For the local extension, an even-radical packet with \(W_d=0\) would satisfy

\[
F_d\ge\frac{512}{257}>C_{\rm pure},
\]

contradicting [LR25] without invoking the full host's abundance. For a squarefree odd-radical packet, the old forced-leaf/first-parent argument applies at \(m=b\), and the old congruences rule it out. Thus the same selected packets have positive charge in a standalone admissible quotient, and

\[
W(Q_{bu}(t))\ge C(ut)-C(u).
\]

The change is removal of host and opposite-source restrictions. It is not a new potential, a new counting identity, or a new proof that these packets charge in the old domain.

### 4.2 Actual binary-source corollaries and stronger precedents

For \(a=2u\), the baseline source is 5 and contributes one direct five-unit. Thus \(W(Q_2(u))=X-1\), giving

\[
\Omega(u)\le X,\qquad
\Omega(u)\le X-1\quad\text{if \(u\) has a prime factor other than 3}.
\]

For \(a=bu\), \(b=2^k\ge4\), let \(X_b\) be the full charge of the intrinsic baseline source when it is ordinary-admissible. Then \(X_b\ge1\) and

\[
\Omega(u)\le2(X-X_b)\le2X-2.
\]

If \(\omega(u)\ge2\), the sharper bound is \(\Omega(u)\le X-X_b\le X-1\). At \(b=4\), the source 17 has the repeated ordinary factor \(3^2\) in \(17+1\), so an actual full source is already inadmissible; do not describe that empty branch as a newly found actual H2 exclusion.

Priority and strength qualifications:

- [LR28, §4] already proves \(\tau(a)-1\le X\) and \(\Omega(a)\le X\) for odd \(a\).
- [LR28, §§5–6] gives \(\Omega(u)\le D_b(X+1)+1\) for any fixed dyadic layer and \(\Omega(s)\le2X\) in the odd-\(e\), \(a=2s\) branch.
- The earlier unsigned-packet-cover ledger entry gives \(\Omega(u)\le4(X-1)\) in its high-dyadic domain. This last source was re-read in the preceding continuation, not newly among LR01–LR29.
- The re-read **signed-charge-cores** original, §6, proves
  \(W(B_s)\ge\Omega(s)-1\), and \(W(B_s)\ge\Omega(s)\) if \(3\nmid s\), for its odd-\(e\) domain. With established odd-\(e\) H2 inputs it obtains the stronger
  \[
  \Omega(s)\le W(B_s)\le X-4.
  \]
  The new all-parity \(X\) or \(X-1\) inequalities do not improve this branch.
- The all-parity auxiliary-prime/local-charge work already establishes
  \(\tau(a_{\rm odd}),\tau(e_{\rm odd})=O_\varepsilon(\log(X+2)^{2+\varepsilon})\).
  Those asymptotic restrictions are ultimately stronger than a linear \(\Omega\)-bound. The present elementary formulas are explicit and local, not a replacement for that theorem. Its primary original was read in the preceding continuation; no fresh analytic reproof is claimed here.

The remaining largest-prime-factor and unbounded-dyadic-layer problems are untouched by controlling \(\Omega\) alone.

## 5. Fixed low leaf and moving ancestor: strongest relevant precedents

These readings explain why the initial continuation did not produce a new global cap.

### 5.1 The path cofactor is not controlled by a fixed leaf

[LR26] proves the uniform polynomial bound

\[
n=mt\le50D^6
\]

for every genuine ordinary root-to-leaf path of a binary odd quotient, with its precise total odd path cofactor \(D\). This includes the cofactor-one boundary and improves the earlier [LR04] quotient treatment. If the complete quotient forest is available,

\[
D=\frac{2^{H_{\rm off}}5^W}{F_{\rm off}}
\le2^{H_{\rm off}}5^W.
\]

Hence large \(n\) forces off-path own-base charge or five-charge. Fixed low leaf and bounded five-charge do not bound \(H_{\rm off}\). It would reverse the logic to treat this lower residual-cost requirement as an upper bound.

[LR04] also has a whole-source path cap in terms of the whole odd cofactor. The same omitted-charge issue remains.

### 5.2 A single moving ray is already excluded; several are not

[LR01] proves irrationality of an infinite prime path with multipliers supported on a fixed finite prime set. It does not require a fixed bound on the multiplier exponents. Rational normalization would produce a finite-state recurrence and eventually force a repeated prime divisor/composite label.

It also yields an effective source cap under the strong condition that all ordinary labels above a fixed \(B\) lie on one chain. Consequently an actual unbounded family must, for every fixed \(B\), eventually have incomparable labels above \(B\). This is an existing single-ray obstruction, not a new outcome of the current fixed-leaf analysis.

[LR06] extends the ray argument using bounded reuse of prime factors, but its quantitative finite-path statement requires that the target differ from **every** prefix value. Omitting that hypothesis has explicit short counterexamples in the original. Its composite-label models are not exact \(E\) counterexamples.

[LR07] controls long runs of multiplier 2 from a fixed low center by orders of an actual child prime. It controls such a run, not arbitrary dyadic multiplier words or an arbitrary ancestor depth.

### 5.3 Bounded branching alone is not the proven S-unit hypothesis

[LR02] proves finiteness under bounded leaves **and** fixed ordinary-prime support of the contracted affine intercepts. The latter is extra. Contracted unary segments have equations \(q=Az-\beta\); the intercept \(\beta\) can acquire new ordinary prime factors even when the number of leaves is fixed.

Thus a bounded-leaf divergent family would force some intercept's ordinary prime support to escape. The original does not prove that bounded leaves alone force a fixed-rank S-unit system.

[LR19] obtains effective bounds from bounded mixed-vertex count and bounded dispersion of pure dyadic heights after retaining selected modal heights. Bounded \(X\) controls mixed vertices, but does not supply the missing pure-height dispersion bound. Nor does it prove a uniform number of pure leaves or branch vertices.

### 5.4 Source-free prefixes and order hulls are necessary constraints

[LR03] is an odd-\(e\) H2 prefix theorem with a finite exclusion certificate. It forces low primes to obtain ordinary suppliers instead of being true roots. It does not bound all suppliers or prove termination of the full search.

[LR05] already shows that at bounded \(X\), an unbounded binary source must produce a low leaf with an unbounded true-source ancestor order, using an effective finite low-leaf order hull and prior divisibility restrictions. This identifies the fixed-low-leaf/moving-order phenomenon as an existing necessary escape mechanism. It does not rule it out.

### 5.5 Nested-support results require actual nesting

[LR14] proves exact single-path word restrictions for actual fixed-transfer inclusions under a specified placement of old-root attachments. One new source root is not enough to ensure its path hypothesis.

[LR15] allows distributed attachments and supplies restrictions for one-path or bounded-leaf one-new-root inclusion chains. [LR16] gives minimum growth for multiple new roots and a bounded-leaf, bounded-ratio obstruction. None of these says arbitrary distinct exact solutions have comparable forests.

[LR17] and the later weighted-monomial report [LR08] analyze strictly nested bounded-leaf families. Their rational full products and transcendental proper subproducts do not give general multiray irrationality. The required nesting is not derived from H2.

### 5.6 Large-child theorems have the lower-bound direction

[LR09–LR11] force large ordinary successor factors or dispersed roots under large source-root/valuation hypotheses. [LR18] forces reverse-support complexity. [LR21–LR22] give width or hub-dependent gap inequalities. These are necessary lower bounds on mass, residual complexity, or dispersion. None supplies the missing universal upper bound on those quantities.

The exact global source equality and unique ordinary supply remain indispensable. Relaxed forests, arbitrary fixed leaves, or independently chosen packet closures cannot serve as counterexamples to H2 unless they also satisfy those equalities and the second-source compatibility.

## 6. Verification record and release wording

This reviewer read the 29 listed originals and the inherited signed-charge-cores copy at proof level, checked the logical implication and hypothesis differences above, and read the current \(m=1\)/general-baseline independent note. The current code/results were produced by the other reviewers; their executed-check claims should be attributed to their actual logs. This reviewer did not execute the historical programs or independently rerun their counts.

Recommended description of the present contribution:

> A local extension of the prior pure-forest and equal-transfer quotient methods to an arbitrary ordinary-admissible odd quotient. It completes the branching analysis at baseline 1, rederives baseline 2 from the known squarefree-odd-part classification, handles the remaining dyadic boundary, and obtains explicit local charge-chain consequences. The old pure caps, packet congruences, alternating-layer mechanism, and charged-packet potential are retained with attribution.

Avoid claiming:

- a new pure-forest \(F<2\) theorem;
- the first row-height half-bound or first ancestor-prefix bound;
- a new \(m=2\) unitary-perfect classification;
- classification of existence for every remaining \(m=2^kq^j,\ t=q\);
- a first coefficient-one \(\Omega\)-bound for the odd-\(e\) H2 branch;
- a universal binary-exponent cap, a cap on arbitrary positive-budget extensions, or a proof of H2;
- a complete rereading/reproof of all existing research.

The root agent's final main proof was not yet available to this historical reviewer at the time of this note's initial save. This is a candidate-argument and precedent review; any later release review should identify the exact final file reviewed.

## 7. Immutable source index

Each LR file below was fetched at the fixed snapshot, read in full, and locally verified against its Git blob. Full local paths, byte sizes, SHA-256 hashes, read scope, and negative replay flags are in \(\texttt{leaf_return_history_manifest.json}\).

| ID | Original | Git blob |
|---|---|---|
| LR01 | [Research/2026-12-02/reverse-ray-rigidity/README.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Research/2026-12-02/reverse-ray-rigidity/README.md) | `1c44c156b2735b2f2ae361b5dd02fabc7cd4eb05` |
| LR02 | [Research/legacy/phase9/BOUNDED_LEAF_INTERCEPT_SUPPORT.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Research/legacy/phase9/BOUNDED_LEAF_INTERCEPT_SUPPORT.md) | `58a46592405fd9d4bf060302851db9a73c2bda84` |
| LR03 | [Reports/source-free-prefix-20261204/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/source-free-prefix-20261204/PROOF.md) | `33b0141a20cfdea645809d1b871c14dcbb608fcb` |
| LR04 | [Reports/path-cofactor-quotients-20261206/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/path-cofactor-quotients-20261206/PROOF.md) | `d50a4b747536bba471ed2a50f2b6ee1443ec481f` |
| LR05 | [Reports/low-leaf-order-hull-20261206/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/low-leaf-order-hull-20261206/PROOF.md) | `49a21298152e46df46599c2c61aff25384e79395` |
| LR06 | [Reports/prime-reuse-ray-20261206/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/prime-reuse-ray-20261206/PROOF.md) | `282432a4082dcc0fdeccf5737f66f5b0470d9c18` |
| LR07 | [Reports/long-tail-frontier-20261204/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/long-tail-frontier-20261204/PROOF.md) | `f9480d4c3577f30c3db440d0edfa8af335ce5620` |
| LR08 | [Reports/weighted-monomial-relations-20261207/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/weighted-monomial-relations-20261207/PROOF.md) | `7972433074d42820ea9965874503df5765acccd5` |
| LR09 | [Reports/paired-adic-growth-20261204/UNRESTRICTED.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/paired-adic-growth-20261204/UNRESTRICTED.md) | `1b6ff6027bf99e3d6de980edb5be97bca22305f7` |
| LR10 | [Reports/paired-adic-growth-20261204/ORDER.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/paired-adic-growth-20261204/ORDER.md) | `989ed222a719e36014d65cdefe6355eed54e882f` |
| LR11 | [Reports/paired-adic-growth-20261204/SOURCE_ROOTS.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/paired-adic-growth-20261204/SOURCE_ROOTS.md) | `8caf5672f97efbcf65e8078466b6b5a8f5a25902` |
| LR12 | [Reports/joint-budgets-20261204/ANCESTOR_BOUND.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/joint-budgets-20261204/ANCESTOR_BOUND.md) | `9119cc1014d2491671975b8766205a5573dc05f6` |
| LR13 | [Reports/joint-budgets-20261204/ARBITRARY_DEPTH_GAP.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/joint-budgets-20261204/ARBITRARY_DEPTH_GAP.md) | `d9c898f5981608b6331a84e421e1ad720971d6f1` |
| LR14 | [Reports/single-path-block-20261206/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/single-path-block-20261206/PROOF.md) | `c0547c16fe02104e14ba0c2bf714b1e32e68de8c` |
| LR15 | [Reports/distributed-path-20261206/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/distributed-path-20261206/PROOF.md) | `d0fcfd05ecef19361d1c3ffc9592fd4068188bba` |
| LR16 | [Reports/multi-root-slack-20261206/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/multi-root-slack-20261206/PROOF.md) | `3656f138980c3360a8fa53ef43469e2fc9f787f7` |
| LR17 | [Reports/nested-ray-monomial-20261206/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/nested-ray-monomial-20261206/PROOF.md) | `543f5fcca4dd31d041533875b46153da9b47d016` |
| LR18 | [Reports/reverse-charge-coefficient-20261206/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/reverse-charge-coefficient-20261206/PROOF.md) | `971a729a95185d025b81c26255c16153b406c6ba` |
| LR19 | [Reports/adaptive-alphabet-20261204/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/adaptive-alphabet-20261204/PROOF.md) | `0277f50b706838193b0330e2aed091cfe4736681` |
| LR20 | [Reports/signed-half-ancestor-gap-20261204/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/signed-half-ancestor-gap-20261204/PROOF.md) | `09b0126a4dc81eb050f2a485b0b7741a61676b1b` |
| LR21 | [Reports/joint-budgets-20261204/WIDTH.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/joint-budgets-20261204/WIDTH.md) | `d89cd6b511f10b902413155e63b58c8a1439d606` |
| LR22 | [Reports/joint-budgets-20261204/HUB_MINORS.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/joint-budgets-20261204/HUB_MINORS.md) | `8c7d8053689a9e486eeca34d02f03df7977b63ef` |
| LR23 | [Reports/joint-budgets-20261204/SMALL_ANCESTRAL_GAPS.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/joint-budgets-20261204/SMALL_ANCESTRAL_GAPS.md) | `0596b20371b0fed45ce2c65758e68a7500258d53` |
| LR24 | [Research/2026-12-02/pure-tree-cap/README.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Research/2026-12-02/pure-tree-cap/README.md) | `4a05d7f056d4377c27312e4773d3aafd8aa6357b` |
| LR25 | [Research/2026-12-02/Recovered/pure_prefix_cap/README.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Research/2026-12-02/Recovered/pure_prefix_cap/README.md) | `aa84276ba5dacbca801cf18a24fae43f4bd25230` |
| LR26 | [Reports/uniform-binary-quotient-20261206/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/uniform-binary-quotient-20261206/PROOF.md) | `94b7a45d227d479b43f410e76abc18cd7b397041` |
| LR27 | [Reports/signed-all-parity-20261205/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/signed-all-parity-20261205/PROOF.md) | `35caa8713d1e1ad361ee3d129b6e93d2057c7317` |
| LR28 | [Research/2026-12-02/prime-power-budget/README.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Research/2026-12-02/prime-power-budget/README.md) | `9f6110a09862b31975533745b576d314a53f7820` |
| LR29 | [Reports/divisibility-transfer-20261205/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/divisibility-transfer-20261205/PROOF.md) | `086c50b83580abb15868becfe28c2796e5f5ca38` |


### Continuity source re-read for the final multiplicity check

**SC**: signed-charge-cores-20261204/PROOF.md, file blob **401c64b533396744af226521780a36efbc7d22c3**. Its preserved local content was re-read in full and Git-blob-verified, 18,821 bytes:

[Signed-charge-cores at the current fixed snapshot](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/signed-charge-cores-20261204/PROOF.md).

The preceding continuation's unsigned-packet-cover and auxiliary-prime/local-charge readings are used only as explicitly identified continuity references. The external Graham theorem is used from the literature agent's previously verified primary-paper scope; it was not independently re-read here.


---

## 追加監査：公開途中に加わった関連報告

以下は指定した固定版に対する独立監査者の記録全文。主定理の変更ではなく、適用域の取り違えを防ぐ履歴追記として保存する。

# 並行追加報告の固定版監査：transition-digit-runs

監査日：2026-12-07 JST。対象は **61146aecd2d9cf42e0ea9f715bdae02a034bab4b** の追加報告1件に限定する。以後の main や同研究の更新は追跡しない。GitHub への書込みは行っていない。

## 結論

**今回の zero-charge-quotient-rigidity と依存関係の循環・結論の重複・矛盾は確認されなかった。** 並行報告は、実際の二進源森林の包含で、複数の旧根を純 unary path によって同時に上へ延長するときの、増分 intercept の二進 run 数に対する必要条件を示す。一方、今回の報告は整数商 \(Q_m(t)=(2^{mt}+1)/(2^m+1)\) の独立した完全普通閉包を扱う。対象構造を同一視してはならない。

この追加報告を新たな全域上界、H2 の解決、あるいは今回の純商候補の存在・非存在判定に合成する根拠はない。今回の主報告の数学的結論・新規性記述を変更すべき箇所は見つからなかった。

## 1. 全文を読んだ固定原本

| 原本 | 固定版の Git blob | 確認した範囲 |
|---|---|---|
| [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/61146aecd2d9cf42e0ea9f715bdae02a034bab4b/Erdos1052/Reports/transition-digit-runs-20261207/PROOF.md) | 44a3389eaaf0352e2958d763347734d6e3cc3dbb | 全文。前提、整数合同、run 補題、最終帰結と限界。 |
| [verification.json](https://github.com/miracleyacchi-lab/open-math-research/blob/61146aecd2d9cf42e0ea9f715bdae02a034bab4b/Erdos1052/Reports/transition-digit-runs-20261207/verification.json) | 82d80dd9039b66d21b3946ecb5691f45f1f11ef8 | 全文。記録された有限検証と未形式化の範囲。 |
| [TransitionDigitRunArithmetic.lean](https://github.com/miracleyacchi-lab/open-math-research/blob/61146aecd2d9cf42e0ea9f715bdae02a034bab4b/ResearchVerification/Erdos1052/TransitionDigitRunArithmetic.lean) | 9778ab999184d3b7a7c4993836fd1405b325a4e5 | 全文。2個の整数補題のみ。 |

原本3件は scratch に保存し、Git blob を照合した。台帳全体や並行研究の他の報告を追加で再読したという意味ではない。今回の主報告については、公開後のローカル PROOF の定義・冒頭の主張を照合した。この追記はその主報告全体に対する新しい release review ではない。

## 2. 並行報告の正確な前提と結論

前提は actual source forests \(D\subsetneq D'\)、同じ移送量 \(X\)、\(a<a'\) であり、差集合は \(r\ge2\) 本の非空・互いに素な純 unary path である。それぞれ旧根 \(p_i\) を新根 \(p_i'\) に延長し、他の根と直接の5因子は固定された奇数積 \(C>1\) をなす。したがって

\[
C\prod_i p_i=2^a+1,\qquad
C\prod_i p_i'=2^{a'}+1,\qquad
a'=a+\sum_i H_i,
\]

\[
p_i'=2^{H_i}p_i-D_i,\qquad
M=\min_i H_i,\qquad
C\prod_iD_i\equiv(-1)^r\pmod{2^M}.
\]

\(b_i\) を \(D_i\bmod2^M\) の長さ \(M\) の二進語中の one-run 数、\(B=\lfloor\log_2(C+1)\rfloor\) とすると、

\[
M\le B\left(2^{r+1}\prod_i b_i+1\right).
\]

さらに旧根と源の大きさを使って

\[
C\frac{\prod_i p_i}{\max_i p_i}
<
2^{\,B(2^{r+1}\prod_i b_i+1)}
\]

を得る。従って \(r,C\) が固定で全旧端点が発散するような対象遷移列では、\(\max_i b_i\) が発散しなければならない。

これは**増分に必要な run 複雑度の下界**である。run 数、path 数、固定部分 \(C\)、指数、あるいは一般解族の大きさを上から抑える定理ではない。同時に全端点が動く隣接遷移が常に存在するという主張もなく、必要なら複数の遷移をまとめるという条件付きの使用である。

## 3. 今回の純商定理との関係

### 3.1 共通の入力と独立した追加部分

共通する既存入力は ordinary supplier uniqueness、正確な source cancellation、同じ \(X\) における abundance 比、純 dyadic path の affine 表現である。並行報告自身は weighted-monomial、nested-ray-monomial、nested-packet-gap、odd-quotient-packing、および旧 global digit-complexity 記録を参照する。

この固定版には zero-charge-quotient-rigidity の分類、\(m=1\) の分岐排除、\(b=4\) の境界、\(\Omega(t)\) の charge-chain 系を用いる箇所はない。追加部分は、terminal \(M\) 桁に切り詰めた intercept の run 数と、固定奇数 \(C\) の逆元合同を結ぶ点である。

### 3.2 差集合は完全閉包ではない

重要な適用域の相違として、並行報告の \(D'\setminus D\) は**旧根に接続する開いた path 部分**である。各 path の最下段の ordinary child \(p_i\) は差集合の外にある。

したがって、新しい行の \(v_5(p+1)\) がすべて零であることから、その差集合を standalone の complete pure closure \(\mathcal C(Q_m(t))\) として扱うことはできない。今回の純商定理を適用するには、別途正しい整数商とその完全 ordinary closure を得る必要がある。

### 3.3 実際の source 整除遷移とは別の構造

並行報告は \(a'=at\)（\(t\) 奇数）を仮定しない。もしこの条件を追加すれば \(2^a+1\mid2^{a'}+1\) なので、旧 source root \(p_i\) は新しい source からも供給される。一方、延長 path は同じ \(p_i\) を ordinary parent からも供給する。これは supplier uniqueness に反する。

従って、非空の旧根延長を行う並行報告の配置は、今回の actual odd-source-divisibility の場合と実質的に別の領域である。今回の分類によって「一般の固定 \(X\) 森林包含」を排除した、または並行報告によって残りの \(m=2^kq^j,\ t=q\) 候補を排除した、と述べてはならない。

## 4. 証明の限定点検

原文の整数論部分を確認し、以下の推論に不整合は見つからなかった。

- 奇数 \(C>1\) と \(\epsilon=\pm1\) に対する \(Cx\equiv\epsilon\bmod2^M\) では、\(k\ge1\) の剰余係数 \(t_k=(Cx_k-\epsilon)/2^k\) が \(1\le t_k\le C-1\) に入る。0-run は \(t_k\)、1-run は補数 \(C-t_k\) の dyadic divisibility を使い、初期1-run は \(2^\ell\mid C+\epsilon\) を使う。切り詰めた最終 run も含めて長さは \(B\) 以下となる。
- modulo \(2^M\) の \(\pm2^j\) の加減算は、隣接 bit の等否を高々2箇所しか変えない。従って signed powers が \(L\) 個の和は高々 \(2L+1\) runs を持つ。
- 各 one-run は2つの冪の差なので、積の signed expansion は高々 \(L=2^r\prod b_i\) 項となる。これに inverse-run bound を適用して表示式が得られる。
- \(C=1\) の例 \((2^M-1)^2\equiv1\bmod2^M\) は、その仮定が必要なことを示す**合同式の反例**であり、actual H2 の反例ではない。
- 固定 dyadic layer の共通 divisor \(2^b+1\) を unchanged factor \(C\) に含める部分は、true source root が親から再供給されないことを使う。ここから得られるのは \(C\ge2^b+1\) であり、\(C\) の上界ではない。

この確認は記載された条件付き定理の点検であり、原報告が参照する nested normal form 全体を新たに証明したものではない。

## 5. 検証記録と形式化の範囲

固定 verification.json は、primary の inverse-run checks 31,680、signed-flip checks 36,868、intercept-product checks 10,000、\(C=1\) controls 299、independent の lifted-inverse checks 1,176、signed sums 10,000、signed updates 173,804 を記録する。両実装の byte-identical replay は**原報告の記録**であり、この追記の監査者はコードを再実行していない。

同 JSON は actual H2 witnesses を0とし、exact relaxed control に all_prime=false を明示する。これは真正解の発見ではない。Lean status は candidate; no local Lean executable である。

Lean 原本の宣言は次の2個に限られる。

- transition_run_modulus_lt：\(t=qs,\ s\ge1,\ t<c\) から \(q<c\)。
- transition_one_run_complement：\(t+c(q-1)=qu\) から \(q(c-u)=c-t\)。

これらは基本的な整数計算補題であり、bit-run の組合せ論、prime forest、source transition、全体の条件付き定理を形式化したものではない。ファイル末尾の print axioms 命令の存在から、実行済みの kernel acceptance や公理監査を推定しない。

この固定版で監査を閉じる。追加報告の先行性・依存関係を今回の履歴へ記録する以外に、主報告の修正や新たな GitHub 書込みは不要と判断する。
