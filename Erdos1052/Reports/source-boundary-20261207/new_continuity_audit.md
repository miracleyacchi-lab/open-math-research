# Continuity audit after the completion audit

## Result and precise scope

Research snapshot: `ebd5421a47a724ae046024115785a43621d8e9f3`. Ledger blob: `ccfc3be3f9ce3f6df5a79f3653d29e5f3f549db6`.

The entire ledger suffix after `<!-- completion-audit-20261207:end -->` was read: **34,898 characters**. The six newly listed mathematical reports were fetched at this fixed revision and read in full. Five supporting texts on uncoloured reconstruction, the exact H2 statement, and the all-e 41 exclusion were also read. Two further older originals were then read in full to test priority and dependence of the deletion-boundary result. These are the **initial thirteen full original reads**. Before publication, two additional originals from `nested-band-packing-20261207` were fetched and read at the fixed concurrent revision `0d67c2a89b488c74ead2279fb6157b3923f30199`. The accompanying manifest distinguishes those **two concurrent full reads** from the initial thirteen and identifies all fifteen immutable blobs. This agent did not reread the whole concurrently updated ledger or follow later updates.

**None of the new reports closes either general fixed-X binary escape or the unrestricted positive-charge antichain regime.** The strongest fresh unconditional comparison is the distinct-transfer lost-prime theorem in C04 §6. The strongest new fixed-X closure is C01's odd-a result when directly charged root labels are bounded; it does not cover escaping positive charge. The minimum-source theorem does not apply after fixing X and e.

Two completed integrations are recorded here:

1. The earlier all-e bound \(c=v_5(2^a+1)\le1\) strengthens the coarse direct-charge bounds used in the newest report.
2. **For two solutions satisfying the exact H2 premises, uncoloured containment \(P\subseteq P'\) implies \(e'\ge e\).** This follows from the earlier c bound, the odd-e ordinary-supply argument, and the literal H2 residue conditions. A complete short proof and a finite arithmetic certificate appear in §4. This is an integrated elementary corollary; worldwide or archive-wide priority is not asserted.

The source-scale deletion-boundary theorem is a further integration of the old cut/affine identities with the moving-gcd input already used by minimum-source-step. The independently reviewed affine proof applies to a complete admissible source forest alone, without the global exact balance (E). Its overlap and a separate, narrower exact-E proof route are described in §7. The primary note's forest argument and quantifiers were checked here; the external Grieve–Wang primary-source check belongs to the root/recent-audit review and was not repeated by this agent.

## 1. Definitions retained throughout

An exact balance means positive integers \(a,e\) and a finite set of distinct ordinary primes \(P\), excluding 2 and 5, satisfying
\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]
Unique ordinary supply and strict descent give disjoint complete source forests \(D_2,D_5\). Let
\[
c=v_5(2^a+1),\qquad
X=c+\sum_{D_2}v_5(p+1),\qquad
Y=\sum_{D_5}v_2(p+1).
\]
Then
\[
T=\frac{5^X}{2^Y}=(1+2^{-a})F(D_2),\qquad
\frac2T=(1+5^{-e})F(D_5),\qquad
F(S)=\prod_{p\in S}(1+1/p),
\]
\[
1<T<2,\quad Y=\lfloor X\log_2 5\rfloor,\quad
2X\le Y\le a,\quad 1\le X\le e. \tag{1}
\]

The exact target remains
\[
\exists A\ \forall n,\quad \mathcal H(n)\Longrightarrow v_2(n)\le A,
\]
with \(\mathcal H\) the full saved H2 predicate C10. In particular \(e\ge41\), \(8\nmid e\), and odd e implies \(e\equiv1\pmod6\); **even e is included**. The specific filters \(e\not\equiv6\pmod{12}\) and \(e\not\equiv12\pmod{24}\) are important in §4.

The previous equivalence of H2 with the conjunction of
\[
\begin{aligned}
{\bf U}:&\quad \exists K\ \forall\mathcal H\text{-solutions},\ X\le K,\\
{\bf B}:&\quad \forall K\ \exists A_K\ \forall\mathcal H\text{-solutions},\
X\le K\Rightarrow a\le A_K
\end{aligned}
\]
remains unchanged. The new results are restrictions on particular counterexample regimes, not proofs of U or B.

## 2. The six new reports: strongest claims and exact boundaries

| Source | Strongest pertinent conclusion | Premises that cannot be dropped | Residual issue |
|---|---|---|---|
| C01, direct-root-charge | For odd \(a>1\), \(a\le((M-1)/2)^{X-2^r+2}\), where M is the largest **directly charged true binary root** and \(r=\omega(a)\). Bounded X and bounded M exclude divergence even for incomparable supports. Bounded-X odd-a nested chains are finite. | Odd **a**, rather than odd e; actual source roots and complete unique supply; bounded M for the general family conclusion | Directly charged root labels can escape. A mere bound on their number does not bound M. |
| C02, local-root-witness-obstruction | Infinitely many actual prime first-row witnesses satisfy prescribed odd direct charge, exact source order, squarefree restrictions and any fixed small-prime avoidance. | This is expressly a weakened local model | Full source closure, packet compatibility, the opposite source, and the AI size condition are absent. It is not an E counterexample. |
| C03, leaf-retention | Under source-specific AI, bounded-local-cross-charge leaves persist. At bounded total cross charge, nonpermanent bottom vertices have unbounded retained child products; roughly half of old own charge remains. | AI, and the additional bottom-bound hypothesis for its branch-closure corollary | AI is not implied by pointwise convergence. Retained leaves do not force whole-forest inclusion or bounded depth. |
| C04, joint-phase-loss §6 | For every \(X>X'\), a lost old same-colour prime has an explicit bound depending only on \(d=X-X'\). No inclusion, leaf bound, or large-X threshold is needed. | Distinct transfer; “loss” includes a colour switch | At fixed X the phase gap is exactly zero. For unbounded X the lost labels may change, recur, or switch. |
| C05, switch-corrected-phase | With bounded nonzero transfer difference and bounded outgoing old-five dyadic charge, there is a label-independent phase gap; for containment this gives an effective upper bound on old X. | Bounded \(1\le d\le D\) and bounded outgoing charge k | Neither restriction is universal. Fixed-X pairs have \(d=0\), and after fixing e the switching correction disappears. |
| C06, minimum-source-step, including its follow-up | For \(m=\min(a\log2,e\log5)\to\infty\), nested pairs with changed e cannot have slow relative growth of the smaller source if old sources are comparable. Without comparability, slow steps force near-total two-way root exchange and asymptotically sufficient combined transfer. | Uncoloured containment, \(m\to\infty\), \(e'\ne e\); either comparability or the stated low-combined-transfer restriction for the gap conclusion | Fixed-X/e escape, incomparable supports, large steps, and the skew high-transfer switch regime remain. |

These are mathematical/paper statements. The recorded Lean modules contain elementary helpers. Passing a helper module's kernel/axiom checks does not formalize the main forest, limiting, Matveev, Chebotarev, or moving-gcd theorems.

### 2.1 Odd-a direct charge: a substantive but restricted improvement

C01 separates direct root charge from the older notion of charge somewhere below a root. For odd a, the source itself supplies 3 and has c=0; a direct root in a nonbase squarefree cyclotomic packet must include an odd positive w witness. This yields
\[
X\ge 2^{r}-1+\Omega(a)-r,\qquad
\operatorname{rad}(a)\le (M-1)/2,
\]
and the displayed power bound on a. In particular all positive charge remaining on finitely many fixed labels (\(\kappa=0\)) excludes odd-a divergence at bounded X. The phrase “stabilized labels” must not be weakened to ordinary pointwise membership stabilization: labels escaping to infinity carry the missing \(\kappa\).

If s of the r exponent primes escape, the theorem gives
\[
\kappa\ge2^r-2^{r-s}.
\]
Thus \(\kappa=1\) permits only a growing prime-power axis. That axis is not eliminated. With the additional AI condition, C01 reduces the odd-a residual further to eventual prime a and exactly one directly charged root much larger than \(2^{a/2}\). This remains an open configuration.

Odd a in an actual E also forces **even e**, since an odd e would make both sources supply 3. Therefore C01 is not a theorem for the odd-e branch, and it does not remove the even-a part of H2.

C02 is a useful obstruction to a proposed local proof of bounded M. Its true-prime witnesses can have prescribed w=1 and unbounded half-order while passing the stated a-side filters. The explicit complete single-root trees at 8059 and 19819 are still only components, not complete binary sources. None acquires global legality from the all-e c bound: odd a already has c=0. The negative result does not satisfy the stronger AI large-root condition, which the original states explicitly.

### 2.2 Distinct-transfer comparison versus genuine absence

For C04, orient an arbitrary pair so \(X>X'\), and let \(d=X-X'\). Write
\[
R=\max(T/T',T'/T),\quad \delta=R-1,\quad
b=\max(2^{-a},5^{-e}).
\]
Integer separation gives \(\delta\ge5^{-d}\), while \(X\ge d+1\) gives \(b\le(2/5)\delta\). The directional comparison therefore gives
\[
\log F(U_i)\ge\log\frac{1+\delta}{1+b}>\frac{3\delta}{10}.
\]
The universal ordinary-label tail converts this to a bounded lost-prime witness. The later §6 supersedes the earlier large-X thresholds in §2; those superseded thresholds should not be treated as still necessary. The practical cutoffs 8192 for d=1,2 are witnesses' cutoffs, not bounds on the entire support.

Here \(U_i=D_i\setminus D_i'\), so a prime changing colour counts as lost. C05 instead separates genuine absence \(D_i\setminus P'\) from the switched complete subtrees. For a fixed bound on their combined vertex count it obtains a uniform gap without bounding the individual switched labels. The conversion
\[
|A|+|B|\le3d+2k
\]
uses the outgoing old-five dyadic charge k; it does not follow from a small d alone.

In particular, the sentence “a small ordinary prime must disappear” needs qualification: it is same-colour disappearance in C04, and genuine support disappearance in the corresponding C05 corollary only under its extra hypotheses.

## 3. Why the new comparison theorems do not close fixed X

The inherited charged-prefix theorem gives
\[
e\le 5^X\bigl(X+\lfloor\log_5(3X)\rfloor\bigr).
\]
At bounded X, an infinite sequence can be thinned to have e fixed. The complete five-source forest is uniquely determined by \(5^e+1\), so D5, X, Y and T are then fixed as well.

For any two members of this subsequence:

* The switched sets \(D_2\cap D_5'\) and \(D_5\cap D_2'\) are empty, because \(D_5=D_5'\).
* C04 has \(T=T'\), hence no nonzero phase gap.
* C05 has \(d=0\), \(K=1\), and \(Q=1\); its nontrivial-gap alternatives do not apply.
* \(m=\min(a\log2,e\log5)\) stays bounded as \(a\to\infty\), so the essential asymptotic hypothesis of C06 fails.
* In addition \(e'=e\), explicitly outside C06's changed-e theorem.

It is incorrect to choose the larger binary source in place of C06's prescribed smaller old source and retain its estimates unchanged. The source-scale bound on new labels in its proof comes from m. Separate fixed-e inclusion arguments can be stronger, but their overlap with close-inclusion, distributed-path and multi-root-slack was already identified by the root; those should be credited rather than rediscovered as applications of C06.

Nor does diagonal compactness give AI. For every fixed label cutoff one can stabilize membership, but the cutoff required for source-specific AI grows on the scale \(2^{a/2}\) or \(5^{e/2}\). Stabilization at each fixed cutoff supplies no relation between that cutoff and the exponent of the selected host. Thus C03's persistence and path-loss conclusions remain conditional.

## 4. Completed integration: the five exponent is monotone under H2 containment

### Proposition

Let \((a,e,P)\) and \((a',e',P')\) be two exact E solutions whose corresponding integers both satisfy **all premises of the exact H2 target**. If \(P\subseteq P'\), then
\[
\boxed{e'\ge e.} \tag{2}
\]
Also \(a'\ge a\), with strict inequality whenever containment is proper. The latter assertion is the immediate dyadic identity and is not new.

This proposition does not say that e strictly increases. It gives no bound on the length of a chain with e fixed, on a, or on X.

### Proof

**Step 1: the direct source charge is at most one.** C11 establishes, for every positive exact E,
\[
c=v_5(2^a+1)\in\{0,1\}.
\]
The same holds for \(c'\). This is an inherited theorem, derived from the prior global 41 exclusion, not a new assumption.

**Step 2: odd e forces c=1.** If e is odd, the five source supplies 3. Unique ordinary supply then forbids 3 in the binary source, so a is even. It also forbids every ordinary vertex \(p\equiv2\pmod3\), because its successor would supply another 3. All ordinary roots of the binary source are therefore \(1\bmod3\). Reducing
\[
2^a+1=5^c\prod_{\text{binary roots}}p
\]
modulo 3 gives \(2\equiv(-1)^c\). Thus c is odd, and Step 1 gives c=1. The same implication holds at the primed endpoint. In particular \(c'=0\) forces even \(e'\).

**Step 3: H2 excludes 3 from e.** If e is odd, the literal hypothesis \(e\equiv1\pmod6\) gives \(3\nmid e\). If e is even and divisible by 3, the condition \(8\nmid e\) leaves \(v_2(e)=1\) or 2. In the first case e is an odd multiple of 6, excluded by \(e\not\equiv6\pmod{12}\). In the second it is an odd multiple of 12, excluded by \(e\not\equiv12\pmod{24}\). Hence every H2 exponent satisfies \(3\nmid e\), including \(e'\).

**Step 4: containment leaves only one possible decrease, and the filters reject it.** Let
\[
W(S)=\sum_{p\in S}v_5(p+1),\qquad
\Delta W=W(P'\setminus P)\ge0.
\]
The exact 5-adic budgets give \(e=W(P)+c\) and \(e'=W(P')+c'\), so
\[
e'-e=\Delta W+c'-c\ge-1.
\]
If e decreases, integrality forces
\[
e'=e-1,\quad \Delta W=0,\quad c=1,\quad c'=0.
\]
By Step 2, \(e'\) is even; therefore e is odd. H2 at the old endpoint gives \(e\equiv1\pmod6\), so \(e'=e-1\equiv0\pmod6\). This contradicts Step 3 at the new endpoint. Thus e cannot decrease.

Finally \(a=H(P)\), \(a'=H(P')\), and each ordinary row contributes positive dyadic valuation. This proves the stated behavior of a. \(\square\)

### Relation to the new minimum-source report

For **arbitrary** positive exact E pairs, the same earlier c bound improves C06's general estimate from \(e'-e\ge-2\) to
\[
e'-e\ge-1.
\]
For pairs in the exact H2 class, (2) improves it to nonnegativity. The proof of C06 remains valid with its weaker c bound; it was not an erroneous theorem. The monotonicity integration removes a possible negative step inside H2, but does not supply a positive **relative** step or make m grow at fixed e.

### Arithmetic certificate and priority scope

The used e-predicate has period 24:
\[
(e\ \text{odd}\Rightarrow e\equiv1\pmod6),\quad
e\not\equiv6\pmod{12},\quad e\not\equiv12\pmod{24},\quad8\nmid e.
\]
Its admitted residues are
\[
1,2,4,7,10,13,14,19,20,22\pmod{24},
\]
all coprime to 3. The auxiliary standard-library program checks the full period and the finite c,c',\(\Delta W\) split. It checks 384 displayed arithmetic cases; 24 have an algebraically possible decrease before imposing the endpoint predicates, and none survives. For every \(\Delta W\ge1\) nonnegativity is automatic, so no truncation of the infinite charge range is used in the proof.

These are auxiliary residue/charge cases, not E examples. The code does not factor sources, enumerate H2 solutions, or formally verify the forest argument. The root independently checked the mathematical proposition. Targeted ledger searches for e-monotonicity/containment did not locate this exact explicit statement. This does not establish first publication or the absence of an implicit earlier derivation.

## 5. Old uncoloured reconstruction: useful, but not a new universal reduction

C07–C09 date from 2026-12-06 and precede the completion audit. They were freshly read for this integration; they are not new additions in the latest suffix.

For common odd-quotient source divisors g,h and a downward-closed common core I containing their intrinsic complete source components, write
\[
u=H(I)-g,\quad v=W(I)+c_g-h,\quad
T_0=2^u5^v=A/B\ \text{in lowest terms},
\]
\[
q=\frac{(1+2^{-a})(1+5^{-e})}
         {(1+2^{-g})(1+5^{-h})},\qquad U=P\setminus I.
\]
The old exact identity is
\[
J=T_0qF(U),\qquad J=R_I/R_C\in\mathbb N,\quad (J,10)=1.
\]
Consequently
\[
A\max(1-q,F(U)-1)<1
\]
forces exact reconstruction of \((g,h,C)\). If the core is nonexact and \(1-q<1/A\), a genuinely lost prime satisfies
\[
p\le\max(65536,1024A^2).
\]

The additional parameter A is the positive residual numerator. Bounded X does not bound its dyadic part \(2^{\max(H(I)-g,0)}\). Nor does fixed common g make q tend to one: at fixed \(h=e\) and \(a\to\infty\),
\[
q\longrightarrow \frac1{1+2^{-g}}<1
\]
when g remains fixed. This is precisely the situation allowed by coprime exponent-tail antichains. One cannot assert the reconstruction criterion just from a stable finite divisor core and pointwise support convergence.

If reconstruction occurs, C09 gives the exact H2-preservation condition:
\(h\ge41\), together with \(a/g\equiv1\pmod6\) when a is odd and \(e/h\equiv1\pmod6\) when e is odd. The odd-multiple exclusions and dyadic conditions otherwise descend. The all-e c bound introduces no additional preservation premise; it is automatic for any reconstructed exact E. Existence of a qualifying proper reconstruction is still unproved.

## 6. Minimum-source theorem: integration with c≤1 and remaining escape

C06 now contains both the initial comparable-source theorem and the low-combined-transfer follow-up. The initial proof's use of \(c\le1+\log_5a\), and the follow-up's \(c\le2\), can both be replaced in the actual-E setting by C11's stronger \(c\le1\). In particular
\[
\log\prod_{\text{binary source roots}}p
=a\log2-c\log5+\log(1+2^{-a})=a\log2+O(1).
\]
This improves an error term and the elementary sign estimate; it does not remove a structural premise.

The slow-step conclusion without comparability is a necessary **exchange**:
\[
\log R_{\beta\to\beta}=o(m),\quad
\log R_{\beta\to\gamma}=m+o(m),\quad
\log R_{\gamma\to\beta}=m+o(m).
\]
It says almost all of the old smaller source's logarithmic root mass changes colour, with a comparable incoming mass. It is not an impossibility proof. The report itself then forces the old opposite source logarithm divided by m to tend to infinity.

That skewness is also exactly why the comparable-height moving-gcd contradiction cannot simply be reused. For a highly unequal pair of S-unit coordinate heights, a character supported on the smaller coordinate may have height little-o of the maximum height. The exceptional alternative must be treated, rather than declared absent by multiplicative independence alone. The root/recent-audit external review checks the precise Grieve–Wang formulation separately.

The low-combined-transfer inequality
\[
(X+X')\log5\ge m-\log R_{\beta\to\beta}-\log2
\]
then excludes slow steps if \((X+X')\log5\le(1-\delta)m\). It still permits large jumps and high combined transfer. It says nothing about arbitrary incomparable supports. Even a lower bound on every genuine step would permit an infinite geometrically or faster growing sequence unless an additional global restriction were proved.

## 7. Source-scale deletion boundary: exact relation to prior work

The root/recent-audit continuation proves the following sequential statement. For a selected source \(Q=\beta^n+1\) generating a complete admissible finite ordinary forest, let U be a nonempty ancestor-closed deletion and let \(\Pi\) be the product of retained ordinary children whose parent is in U. If
\[
n\to\infty,\qquad
\log\!\left(1+\beta^n(F(U)-1)\right)=o(n), \tag{3}
\]
then
\[
\log\Pi=n\log\beta+o(n). \tag{4}
\]
No second solution, inclusion comparison, or bound on cross charge is part of this formulation. The source-only assumptions are that the ordinary part of Q is squarefree, that all its ordinary prime factors generate the finite forest, and that every row has its full squarefree ordinary child factorization with unique ordinary supply. True roots have no ordinary parent. Each complete row multiplier is even and at least two. The affine proof needs neither the full balance (E), nor \(F(D)<2\), nor an own-charge bound, nor the all-e bound \(c\le1\). The generated-closure qualification excludes unrelated extra components. The latest primary note and root report both state this qualification explicitly.

### 7.1 What is already in the archive

C12, cut-residual-order, already gives for every such cut within its exact-E setting:
\[
QF(U)=\beta^H M,\quad
M=\gamma^{c+W}R_I,\quad
u=M-\beta^{n-H}\in\mathbb N,\quad (u,\beta)=1,
\]
\[
\beta^H u=1+Q(F(U)-1),\qquad
\gcd(Q,M)=\gamma^cR_0. \tag{5}
\]
Here \(I=S\setminus U\), \(R_0\) is the product of untouched true source roots, and
\[
R_I=R_0\Pi.
\]
For \(u>1\), its elementary Dirichlet argument proves
\[
\log_\beta(\gamma^cR_0)<1+3\sqrt{n\log_\beta u}. \tag{6}
\]
It also treats u=1, including the five-source impossibility and the binary smaller-source reconstruction. These are earlier results and must be cited.

C03 already gives one-path loss and unbounded bottom child products at the weaker square-root-scale AI assumption with bounded cross charge. C06 already uses a slow-coefficient moving gcd to prove that the bottom smooth multiplier is subexponential and the attached old-root product has almost full smaller-source mass. The new formulation changes the object to the boundary of **one arbitrary ancestor-closed deletion**, without needing a second E solution or containment.

### 7.2 A narrower exact-E derivation from the old cut identity plus the moving-gcd input

The following alternate route retains C12's exact-E hypotheses. It is not offered as a derivation of the stronger source-only scope from that older statement.

Under (3), replacing \(\beta^n\) by Q inside the logarithm changes the estimate by at most a negligible bounded term. Equation (5) therefore gives
\[
H=o(n),\qquad \log u=o(n).
\]
For \(u>1\), (6) gives \(\log R_0=o(n)\). If u=1, the nonempty five-source case is excluded by C12. In the binary case \(H>0\) and the plus-power gcd is at most
\[
2^{\gcd(n,n-H)}+1\le2^H+1,
\]
so \(\log R_0=o(n)\) here also. The stronger bound by \(2^H+1\) follows immediately from the exact gcd identity in the old proof; its displayed \(2^{n/3}+1\) was a coarser bound for a different application.

It remains to show \(c+W=o(n)\). Since
\[
M=\beta^{n-H}+u,
\]
its logarithm is \(n\log\beta+o(n)\). If the factor \(\gamma^{c+W}\) had a positive logarithmic fraction of n on a subsequence, both coordinates \(\beta^{n-H}\) and \(\gamma^{c+W}\) would have heights of order n, while u has coefficient height o(n). The full-place moving-gcd lemma used in C06 for \(x+u,y\) would contradict the divisibility
\[
\gamma^{c+W}\mid\beta^{n-H}+u.
\]
Thus \(c+W=o(n)\). From
\[
M=\gamma^{c+W}R_0\Pi
\]
one obtains (4).

This route identifies the exact-E conclusion's dependence precisely: **old cut cancellation and source-gcd separation, together with the moving-gcd ingredient already present in minimum-source-step**. It should not be described as a new independent analytic mechanism. The primary affine path proof obtains the stronger source-only scope by a direct argument, rather than by silently dropping C12's hypotheses. There is no claim here that every relevant H2 loss satisfies (3), or that a full-size boundary product contradicts the available budgets.

### 7.3 The leaf relative-gap consequence is already available in the exact-E setting

C13, joint-charge-elimination, assumes the exact balance (E) and proves that after marking any fixed number K of vertices in a true-source collection of positive logarithmic root mass, at least \(\epsilon n\) of weighted own-plus-cross charge remains outside the marks.

Apply that prior theorem with K=1 to the whole selected source and mark a leaf \(\ell\). For large n the ordinary root product has logarithmic mass at least n/2. The total weighted charge is
\[
\log_\beta R_S+\log_\beta F(S)\le n+O(1),
\]
and the marked leaf charge is exactly \(\log_\beta(\ell+1)\). Hence
\[
\log_\beta(\ell+1)\le(1-\epsilon)n+O(1),
\]
so for large n
\[
\ell\le\beta^{(1-\epsilon/2)n}.
\]
Therefore an eventual fixed power saving from the full source for every leaf is an **existing consequence of C13 in the exact-E setting**, not a fresh exact-E contribution of the deletion-boundary note. The stronger source-only scope is not silently attributed to C13. The full boundary product conclusion (4), however, is not asserted in C13 or C12 as read here. The targeted ledger searches likewise did not locate it explicitly. That is the limited priority statement supported by this audit.

## 8. What was and was not verified

**Freshly read:** the entire 34,898-character initial ledger suffix; thirteen initial immutable original texts listed below, including six new reports, three older uncoloured-core texts, the exact target, the previous 41 integration, and two older overlap sources; then two concurrent original texts at the separately pinned revision. The root and recent-audit local primary drafts were also read and reviewed. These are not claims to have reread the whole research archive.

**Mathematical checks performed:** assumptions and quantifiers of each main conclusion; the fixed-X/e specialization; the elementary all-e c integration; the full H2 e-monotonicity proof; the phase-gap orientation and integer-gap argument; the switch-cardinality estimate; the relation of the boundary theorem to the old cut identity/source-gcd theorem; the old joint-charge theorem's exact-E leaf consequence; the source-only affine boundary proof and its sequential-to-uniform quantifiers; and the scope of the two concurrent nested-band manuscripts.

**Executed now:** `new_continuity_auxiliary.py`, with the complete modulo-24 predicate check and the finite charge-case analysis in §4. Its JSON receipt records PASS. The code is stdlib-only and was run with `python -I -S`. The immutable original text files were checked against their Git blobs.

**Not executed now:** the six reports' historical numerical programs, all older proof certificates, any Lean build, or the external analytic proofs. Counts and CI statuses in the new ledger are historical records of those reports, not reruns by this agent. Current CI status was not needed to assess the mathematical scope and was not independently refreshed. The main mathematical theorems must not be called Lean-verified on the basis of the helper-module records.

**External theorem boundary:** this agent read how the internal reports invoke Matveev, Chebotarev/Brun–Titchmarsh, and Grieve–Wang, but did not newly retrieve/reprove those papers. The current Grieve–Wang primary-source application review was delegated to the recent-audit/root work. This is a source-and-integration audit, not a fresh independent reconstruction of every external proof.

The general H2 obligations U and B are still not discharged by the surveyed additions. The positive-charge escaping cases, the absence of a universal AI/containment condition, and the skew/high-step regimes cannot be replaced by an assumed favorable bound.

## 9. Fixed concurrent update: nested-band packing and rational prefix gaps

The two concurrent texts C14 and C15 were fetched and read in full at main `0d67c2a89b488c74ead2279fb6157b3923f30199`. The root reported ledger blob `3ed325e1ce74a2b85d71c751da4710b8bcb0abc0`, with the old prefix preserved and a 6,012-character addition. This agent's additional reading is the two specified manuscripts, not an independent sequential read of that entire new ledger addition. The audit stops at this fixed update.

C14 uses minimum-source retention estimates to bound the number of members of a nested, distinct-e family in a narrow multiplicative band of the smaller source. Its weighted packing argument gives logarithmic counting in that scale and conditional density consequences. Its slow-step conclusion also forces an asymptotically skew pair of old sources. None of these conclusions is an absolute bound on the number of arbitrary solutions or on incomparable supports.

C15 proves an elementary rational prefix-gap lemma for a product of a bounded number of factors \(1+1/p\), then applies it to nested exact balances with a bounded number of new ordinary labels. Changed-e pairs satisfy comparisons of the form \(e\le C_K(a'+1)\) and \(a\le C_K(e'+1)\). Combining these with earlier close-inclusion and minimum-source results forces exponential growth of a along any infinite proper nested chain with a fixed bound K on the number of added labels at each step, including chains with repeated e. This excludes bounded edits together with subexponential parameter growth; it does not exclude an infinite exponentially growing chain.

The use in these manuscripts of the older bounds \(c\le2\) and \(e'-e\ge-2\) is weaker than C11's all-e \(c\le1\), but remains valid. Under the exact H2 premises at both endpoints, §4 improves the comparison further to \(e'\ge e\). These improvements do not erase containment, bounded-edit, distinct-e, large-minimum-source, or source-comparability premises where those are used. In particular C14 cannot be applied to the fixed-X/e branch by treating its minimum source as divergent.

The concurrent results do not state the boundary product theorem (4). Their main objects are families of nested pairs and edit counts; the new primary theorem concerns one arbitrary source-only ancestor-closed deletion. Their proof mechanisms share inherited forest identities and minimum-source analytic inputs, so the present report makes no claim that all techniques are independent. The older close-inclusion original cited by C15 is an inherited dependency, not a fresh original reread or re-execution in this continuation.

## 10. Independent review of the new primary drafts

The local `source_boundary_README.md` and `new_unbounded_attempt.md` were read. No blocking mathematical defect was found in the source-only boundary theorem or the exact-H2 e-monotonicity corollary.

For the boundary theorem, each deleted label is at least \(\exp(n\log\beta-o(n))\). Antichain product bounds and ancestor closure therefore force a single deleted path. If its bottom is \(p_1\), its true root is r, and \(p_1+1=M_1B\), the affine recurrence gives
\[
r=GM_1B-D,\qquad D+1\le2G,\qquad r-1\ge G(p_1-1).
\]
Thus \(\log G=o(n)\), and the exact source factor \(C=Q/r\) also has \(\log C=o(n)\). The integer relation
\[
CGM_1B=\beta^n+R,\qquad R=1+CD\ge2,\qquad\log R=o(n)
\]
uses the true source root, not a freely chosen local path. The own-base part of \(M_1\) is subexponential by valuation of R. If the opposite-base part had positive logarithmic mass, the comparable-height specialization of the moving-gcd theorem would contradict its divisibility into \(\beta^n+R\). The exception is excluded by the fixed nonzero character height bound, with both coordinate heights comparable to n. Consequently \(\log M_1=o(n)\) and \(\log B=n\log\beta+o(n)\). Since \(B\le\Pi\le BG\), the asserted boundary mass follows. The total smooth row mass and deleted path length are likewise sublinear. No global exact-E budget was inserted in this argument.

The quantified form \(\forall\delta\in(0,1)\ \exists\varepsilon_\delta,N_\delta\) follows by contradiction from a sequence with \(\varepsilon_j\to0\) and \(n_j\to\infty\). It is qualitative; no effective constant relation is supplied. The application in the root report requires a source-scale loss bound and a subexponential promotion-boundary product. These are sufficient conditions for eventual retention, not conditions proved for every solution sequence. Colour changes among retained labels remain possible.

For e-monotonicity, the root report retains the literal H2 residue filters, both endpoint assumptions, and even-e cases. The argument in §4 is complete. It neither asserts general all-E monotonicity nor repeats the previously rejected claim that all exact balances have \(a\equiv2\pmod4\).

Two scope clarifications requested in review are reflected in the latest local drafts: the source-only forest is finite and generated by the source primes, and the old C13 leaf-gap attribution is explicitly restricted to the exact-E setting. The external Grieve–Wang primary-source check was done by recent-audit/root. The root's separate exact-arithmetic boundary controls were not re-executed by this agent. No analytic theorem or main H2 argument is represented as a Lean-verified theorem on the basis of helper CI.

## 11. Immutable source index

| ID | Original | Blob | Fresh read |
|---|---|---|---|
| C01 | [Erdos1052/Reports/direct-root-charge-20261207/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/direct-root-charge-20261207/PROOF.md) | `652d9ceabfa8fdd846d8c893754ab13c0fa8bf72` | Full published text |
| C02 | [Erdos1052/Reports/local-root-witness-obstruction-20261207/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/local-root-witness-obstruction-20261207/PROOF.md) | `c4af04e521e49cf000ccd115cedfb714db48851e` | Full published text |
| C03 | [Erdos1052/Reports/leaf-retention-20261207/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/leaf-retention-20261207/PROOF.md) | `733adf96dd25a25f38c630ac31d9194cddb0b665` | Full published text |
| C04 | [Erdos1052/Reports/joint-phase-loss-20261207/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/joint-phase-loss-20261207/PROOF.md) | `8908c1d82186e726bb3b7fc04809e1464bc6dc57` | Full published text |
| C05 | [Erdos1052/Reports/switch-corrected-phase-20261207/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/switch-corrected-phase-20261207/PROOF.md) | `25c53d80eae160fc79f466a1c9d624d512fd5bf5` | Full published text |
| C06 | [Erdos1052/Reports/minimum-source-step-20261207/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/minimum-source-step-20261207/PROOF.md) | `4056e28ae6d5eace9b61b936004694cd539ffeb2` | Full published text |
| C07 | [Erdos1052/Reports/joint-uncoloured-core-20261206/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/joint-uncoloured-core-20261206/PROOF.md) | `88de6c29a73a5d4a4c954007ccd0268c449a20da` | Full published text |
| C08 | [Erdos1052/Reports/joint-uncoloured-core-20261206/TAIL.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/joint-uncoloured-core-20261206/TAIL.md) | `9efd3effeb28c1540141b1e8b034da6642640035` | Full published text |
| C09 | [Erdos1052/Reports/joint-uncoloured-core-20261206/H2_PRESERVATION.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/joint-uncoloured-core-20261206/H2_PRESERVATION.md) | `9c256edd367d15e8a1123d50c7634a37321361e7` | Full published text |
| C10 | [Erdos1052/Reports/completion-audit-20261207/TARGET_H2.txt](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/completion-audit-20261207/TARGET_H2.txt) | `b9ea54b770ec502f2dc5884bfa3e4178546b9985` | Full published text |
| C11 | [Erdos1052/Reports/completion-audit-20261207/GLOBAL_41_COROLLARY.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/completion-audit-20261207/GLOBAL_41_COROLLARY.md) | `9b00d4ca1e86c4c9a71f7ea67e71c291bd06cc15` | Full published text |
| C12 | [Erdos1052/Reports/cut-residual-order-20261206/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/cut-residual-order-20261206/PROOF.md) | `32ca7a695a2a1f0472d298fcc6ad657d18bf46f0` | Full published text |
| C13 | [Erdos1052/Reports/joint-charge-elimination-20261205/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/joint-charge-elimination-20261205/PROOF.md) | `9461db07137f07b5d93248f96fab2351f4b233a0` | Full published text |
| C14 | [Erdos1052/Reports/nested-band-packing-20261207/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/0d67c2a89b488c74ead2279fb6157b3923f30199/Erdos1052/Reports/nested-band-packing-20261207/PROOF.md) | `967aef1b349f43517233ecdb0471184f40430f16` | Full concurrent published text |
| C15 | [Erdos1052/Reports/nested-band-packing-20261207/PREFIX_GAP.md](https://github.com/miracleyacchi-lab/open-math-research/blob/0d67c2a89b488c74ead2279fb6157b3923f30199/Erdos1052/Reports/nested-band-packing-20261207/PREFIX_GAP.md) | `eb54b7e3362d83a932e87f1cb474b0f352315014` | Full concurrent published text |

The full ledger at the pinned revision was searched by topic; only the identified suffix was read sequentially in full in this continuation. Some remote reports expressly identify themselves as condensed versions of local manuscripts. Reading their entire published text is not a claim to have retrieved an unpublished longer manuscript.
