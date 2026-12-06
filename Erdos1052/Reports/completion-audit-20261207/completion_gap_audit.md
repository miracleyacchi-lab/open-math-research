# Completion-gap audit for Erdős 1052

## Scope and result

Fixed research revision: `ec566b34c935bbeb849c31239d39ec2ebd814e8f`; starting ledger blob: `50fb6310d79bb45d52343f191b468270f1f96022`. This is a targeted integration audit of the exact H2 target, the ancestor reduction interfaces, and the finite-versus-unbounded gaps. It is not a fresh full reading of every archived report, a rerun of all historical certificates, or an independent Lean build.

**The original H2 is not proved by the results audited here.** The two exhaustive residual regimes are bounded transfer \(X\) with an escaping binary exponent \(a\), and unbounded transfer \(X\). The prior theorems impose substantive restrictions on both, but none supplies the missing uniform upper bound.

There is, however, a useful completed integration:

\[
\boxed{\text{Every positive exact balance E has }41\notin P,\qquad
v_5(2^a+1)\le1.}
\]

The first assertion combines the old global-followup Theorem A with elementary cases \(e=1,2\). Its unbounded-tail argument and its finite certificate were checked. It implies that the previously retained local exponent \(a_*=2173610\) has **no full E completion for any positive \(e\)**. No complete factorization of \(2^{a_*}+1\) or analysis of the retained path through 199 is needed. This is an integration of prior work, not a proof of H2 and not a new large classification theorem.

Source labels CG01–CG12 and A01–A04 refer to the immutable index at the end and the accompanying JSON manifest. Earlier LR sources are the original files recorded in `leaf_return_history_manifest.json`; they were read in the preceding audit, not all freshly reread here.

## 1. The exact quantified target

The target is

\[
\texttt{Erdos1052.erdos\_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2}.
\]

Its exact proposition is \(\exists A\in\mathbb N\;\forall n\in\mathbb N,\ 
\mathcal H(n)\Rightarrow v_2(n)\le A\). In CG01, \(\mathcal H(n)\) consists of all of the following:

1. \(n\) is unitary perfect.
2. For every prime \(p\ne2\), \(p^2\mid n\) if and only if \(p=5\). Thus 5 is the only repeated odd prime.
3. With \(e=v_5(n)\), \(e\ge41\); if \(e\) is odd, \(e\equiv1\pmod6\).
4. For
   \[
   D=\{5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38\},
   \]
   one has \(e\not\equiv d\pmod{2d}\) for every \(d\in D\).
5. With \(a=v_2(n)\), \(a\not\equiv3,5\pmod6\), \(a\not\equiv5\pmod{10}\), and \(a\not\equiv7\pmod{14}\).
6. For
   \[
   V=\{2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,
   25,26,27,28,29,30,31,32\},
   \]
   \(a\not\equiv2^r\pmod{2^{r+1}}\) for \(r\in V\).
7. \(8\nmid e\), and none of \(11497,18013,11071\) divides \(e\).

In particular, **even \(e\) is included**. The conditional clause concerning odd \(e\) cannot be used as an assertion that \(e\) is odd. The original dyadic filters on \(a\), by themselves, leave \(v_2(a)\in\{0,1,20,24\}\cup[33,\infty)\); later necessary conditions may narrow this set, but a finite list of excluded layers is not an upper bound.

The order of quantifiers matters. Bounds such as \(A(X)\), \(A(L,K)\), or \(A(J)\) do not prove H2 unless those additional parameters are first uniformly controlled over **all** \(\mathcal H\)-solutions.

### 1.1 Normalization and the two genuine source forests

Write
\[
n=2^a5^e\prod_{p\in P}p,\qquad a,e>0,
\]
where \(P\) is a finite set of distinct primes outside \(\{2,5\}\). The unitary-perfect equation is
\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

Every ordinary prime has exactly one incoming occurrence on the left. All ordinary factors of the two sources and of every \(p+1\) must occur in \(P\). An ordinary child \(q\mid p+1\) satisfies \(q\le(p+1)/2<p\). Thus there are no directed ordinary cycles; unique supply gives intrinsic, disjoint, complete forests \(D_2,D_5\) rooted at the ordinary factors of \(2^a+1\) and \(5^e+1\), respectively. They exhaust \(P\).

For \(h_p=v_2(p+1)\ge1\), \(w_p=v_5(p+1)\), define
\[
c=v_5(2^a+1),\quad
X=c+\sum_{D_2}w_p=e-\sum_{D_5}w_p,\quad
Y=\sum_{D_5}h_p=a-\sum_{D_2}h_p.
\]
With \(F(S)=\prod_{p\in S}(1+1/p)\),
\[
T=\frac{5^X}{2^Y}=(1+2^{-a})F(D_2),\qquad
\frac2T=(1+5^{-e})F(D_5). \tag{1}
\]
Both quantities lie strictly between 1 and 2. Hence
\[
Y=\lfloor\log_2 5^X\rfloor,\quad
2X\le Y<3X,\quad
X\le e,\quad Y\le a,
\]
\[
|D_2|\le a-Y,\qquad |D_5|\le Y,\qquad |P|\le a. \tag{2}
\]
These statements hold for both parities of \(e\), and need no leaf bound. The integration in §2 gives \(c\le1\); it does **not** bound the distributed charge \(\sum_{D_2}w_p\), so it does not supply a uniform bound on \(X\).

## 2. A completed integration: excluding 41 for every exact E

### 2.1 What the original theorem actually proves

CG05, Theorem A, assumes \(a\ge6,e\ge3\) and exact E, and proves \(41\notin P\). It does not assume odd \(e\), a bound on \(X\), or a bound on the total number or size of vertices.

If \(41\in P\), its row \(41+1=2\cdot3\cdot7\) forces \(3,7\in P\), with 41 the unique ordinary supplier of both. Every ordinary prime other than 3 and 41 is then \(1\bmod3\): any other \(2\bmod3\) vertex would supply 3 a second time.

At the cutoff \(B=1000\), exhaustive ordinary closure and unique-parent checks leave 27 eligible primes in seven disjoint components. The original exact verifier CG12 was read in full, and its `prove_41()` function was executed in isolation. The result was:

| Low component | Maximizing feasible set | Maximum abundance | Maximum low roots | Feasible subsets |
|---|---|---:|---:|---:|
| \(3,7,41,163,409\) | \(3,7,41,163\) | \(256/163\) | 1 | 3 |
| \(19,37,73,151,379,607,739,757\) | \(19,37,73\) | \(80/73\) | 1 | 9 |
| \(31,61,487,619,991\) | \(31,61,487\) | \(512/487\) | 1 | 6 |
| \(79,157,313,631\) | \(79,157,313\) | \(320/313\) | 1 | 5 |
| \(127\) | \(127\) | \(128/127\) | 1 | 2 |
| \(199,397\) | \(199,397\) | \(400/397\) | 1 | 3 |
| \(499,997\) | \(499,997\) | \(1000/997\) | 1 | 3 |

The 31 feasible subsets are the sum of the per-component counts, not a count of all Cartesian-product assignments. The product of the seven maxima is
\[
F_{\rm low}\le
\frac{171798691840000000}{91174449403139467}.
\]

The proof controls **all** larger primes rather than stopping the search at 1000. Partition the high vertices into ascending paths attached to low-prefix roots or beginning at high smooth leaves. A path from a first high label \(r>B\) has reciprocal sum at most \(2/(r-1)\le2/B\). At most seven such paths attach to low roots. A high leaf has the form \(\ell=2^h5^w-1\), \(h\ge1,w\ge0\); its residue \(1\bmod3\) forces \(h+w\) odd. Summing over all such smooth integers safely overcounts possible prime leaves and gives
\[
T(1000)=4\!\!\sum_{\substack{h\ge1,w\ge0\\h+w\ {\rm odd}\\2^h5^w>1000}}
2^{-h}5^{-w}=\frac{2303}{144000}.
\]
Thus the total high reciprocal mass is at most
\[
\beta=\frac{14}{1000}+T(1000)=\frac{4319}{144000}<1,
\]
and the usual positive-product expansion gives
\[
F(P)\le \frac{F_{\rm low}}{1-\beta}
=\frac{24739011624960000000000}{12735338267079923890027}
<\frac{1600}{819}. \tag{3}
\]
But E requires
\[
F(P)=\frac{2^{a+1}}{2^a+1}\frac{5^e}{5^e+1}
\ge \frac{2^7}{2^6+1}\frac{5^3}{5^3+1}
=\frac{1600}{819}.
\]
This is the contradiction.

The mathematical path/tail reasoning was checked independently in this audit; the recent-audit agent also read the original proof and confirmed that unique parent, rather than an unjustified independent-path assumption, supports the partition. The root agent reports a separate standard-library implementation reproducing the 27 primes, seven components, 31 component subsets, and exact rational upper bound. Our own preserved execution is the **original** verifier replay, not that independent implementation.

The original report also has Theorems B and C. Their statements were read with the report, but their large dual certificate was not fully read or rerun. No claim of reproducing those certificates is made here.

### 2.2 Extending the old theorem to all positive e

Assume \(41\in P\) in exact E.

* Since \(3,7,41\in P\), their dyadic costs are \(2,3,1\), respectively. Equation E gives \(\sum_P h_p=a\), so \(a\ge6\).
* If \(e=1\), the five source \(5+1=6\) and the row \(41+1=42\) both supply the ordinary prime 3, impossible.
* If \(e=2\), the five source \(26\) forces \(13\in P\). The rows \(13+1=14\) and \(41+1=42\) both supply 7, impossible.
* If \(e\ge3\), CG05 Theorem A applies.

Therefore \(41\notin P\) for every positive exact E. This conclusion concerns the entire balance, not a stand-alone ordinary-admissible source forest.

### 2.3 Direct binary five-charge and the retained local exponent

If \(25\mid2^a+1\), then \(\operatorname{ord}_{25}(2)=20\) and \(a\equiv10\bmod20\). As \(2^{10}+1=25\cdot41\), odd-multiple factorization gives \(41\mid2^a+1\). Exact E would force \(41\in P\), contradicting §2.2. Hence
\[
v_5(2^a+1)\le1. \tag{4}
\]
In the layer \(a=2s\), \(s\) odd, LTE gives \(v_5(2^a+1)=1+v_5(s)\); thus \(5\nmid s\). This implication is valid for all positive \(e\).

Now \(2173610\equiv10\bmod20\), so **no exact E can have \(a=2173610\), at any positive e**. The existing local path
\[
13041661\longrightarrow6520831\longrightarrow199
\]
and its additional charge are unnecessary for this global conclusion. The small arithmetic check retained in `completion_gap_retained_path_check.json` verified that path and its modular source divisibility, but the shorter argument above is stronger.

A previous status “unresolved by this source probe” can still accurately describe what that isolated local probe proved. It must no longer be paraphrased as “a remaining possible full E solution.” This is a scope correction and an overlooked combination of old results; it does not show that the local source-only calculation was wrong.

### 2.4 A rejected parity extension

The tempting claim “all exact E force \(a\equiv2\bmod4\), regardless of e” was considered and explicitly rejected. For even \(e\),
\[
(5^e+1)/2\equiv1\pmod3,
\]
not \(2\bmod3\). Forgetting the factor 2 creates a false forced ordinary prime \(2\bmod3\). In particular 3 can belong to the binary forest in an even-e solution. The odd-e modular argument must retain its parity hypothesis. No all-parity assertion \(a\equiv2\bmod4\) is used in this report.

## 3. An exact description of the unclosed H2 gap

On the class \(\mathcal H\) of §1, define:

\[
\begin{aligned}
{\bf U}:\;&\exists K\ \forall n\in\mathcal H,\quad X(n)\le K;\\
{\bf B}:\;&\forall K\ \exists A_K\ \forall n\in\mathcal H,\quad
X(n)\le K\Longrightarrow a(n)\le A_K.
\end{aligned}
\]

Then
\[
\boxed{\mathrm{H2}\quad\Longleftrightarrow\quad {\bf U}\ \text{and}\ {\bf B}.} \tag{5}
\]
The forward implication uses \(2X\le a\). Conversely choose the one \(K\) supplied by U, and then the \(A_K\) supplied by B.

This is a logical reformulation, not a new bound. Neither U nor B is supplied by the audited results. Equivalently, from any counterexample sequence with \(a\to\infty\), one can extract either a bounded-X subsequence or an \(X\to\infty\) subsequence. These alternatives exhaust the issue; more low-parameter experiments cannot substitute for excluding them.

### 3.1 What is already known when X is bounded

CG08 proves, for both parities and with no root/leaf cap,
\[
e\le5^X\bigl(X+\lfloor\log_5(3X)\rfloor\bigr). \tag{6}
\]
More precisely, if \(m\) is the number of positive five-charged vertices of \(D_5\),
\[
e\le2^mX+(2^m-1)\lfloor\log_5Y\rfloor,\qquad m\le Y.
\]
Thus bounded \(X\) does bound \(e\), \(Y\), and \(|D_5|\). There are only finitely many possible \(e\), and for each \(e\) its complete ordinary source closure is forced. An infinite bounded-X sequence can therefore be thinned to have \(e,D_5,X,Y,T\) all fixed.

The unresolved side is \(D_2\). Equation
\[
(1+2^{-a})F(D_2)=T
\]
can approach the fixed rational \(T\) as \(a\to\infty\), while the number of binary vertices, their path lengths, or their combinatorial complexity grows. Nothing in (6) bounds \(|D_2|\).

CG03 makes the stable-source alternatives precise. Bounded X rules out an infinite stable divisor core. After subsequences, either the dyadic part of \(a\) escapes and the stable binary root core is empty, or
\[
a_j=g\,t_j
\]
with fixed \(g\), odd pairwise coprime escaping tails \(t_j\), and source gcd exactly \(2^g+1\). Residual true-root sets can be made disjoint. **Their complete descendant sets need not be disjoint.** The prior two-path theorem forces repeated bounded leaf witnesses in large residual forests; it does not prohibit them.

A fixed low vertex can have its supplier tend to infinity. Pointwise convergence of finite low-label prefixes does not therefore produce a fixed infinite ancestry path. The correct boundary alternative—fixed source core, infinite stable ancestry, or a finite limit component attached through escaping suppliers—was analyzed in `ancestor_history_limit_forest.md`. It cannot be collapsed into “one infinite ray,” nor does compactness imply that the actual finite hosts are nested.

The existing single-ray irrationality theorem excludes a single pure unary prime ray in its stated regime. CG08 supplies an explicit disjoint odd-integer multi-ray countermodel to the unsupported inference that a product of several irrational limits must be irrational. That model includes composite labels and lacks the true source equations; it is not a counterexample to H2. Its purpose is to identify why the single-ray argument does not close B.

A sufficient unresolved fixed-X theorem is:

> For each fixed genuine five-source forest and the resulting rational target T, the binary forests that complete exact E have bounded source exponent a.

An even stronger theorem excluding repeated low-leaf pairs in the coprime escaping-source regime would also suffice there. Neither should be inserted as a lemma merely because its conclusion is plausible.

### 3.2 What is still missing when X is unbounded

Here \(a\ge2X\to\infty\) and \(e\ge X\to\infty\). Bound (6) is relative to X, so it does not contradict this regime. Direct source charge \(c\le1\) leaves arbitrarily much of X potentially distributed among binary descendants.

Source-layer charge bounds, root-count estimates, reciprocal tail estimates, low-leaf witnesses, and the new zero-charge quotient classification give useful necessary structure. They do not provide a uniform bound on all charged packets or on the sizes of their odd prime indices. For example a bound on \(\Omega(t)\) allows \(t\) to be one arbitrarily large prime. Excluding long divisibility chains does not exclude infinite divisibility antichains.

The cancellation estimates on Boolean cut cubes control large gcd values, including small-prime accumulation. They are upper estimates on cancellation, not upper estimates on reduced height. Since reduced height contains division by the cancellation gcd, smaller gcd generally gives **larger** reduced height. A proof requiring many low-height blocks cannot obtain their existence by reversing this direction.

Likewise the two weak budget conditions for the canonical joint closure are equivalent to E by CG09. That is a useful recognition theorem: sufficiently large budgets force no ordinary collisions and exact budget equality. It does not itself prove that one budget is always insufficient at large a. The missing global estimate has to connect actual source arithmetic to a uniform budget shortfall or another genuine contradiction.

## 4. What the conditional finiteness results do and do not say

| Established implication | Required parameter bound | Missing implication |
|---|---|---|
| \(|D_2|\le N_0\Rightarrow a<2^{128(N_0+1)(1+\operatorname{bitlength}(N_0+1))}\) [CG02] | All binary vertices, not only roots or leaves | No uniform cap on \(|D_2|\) |
| \(|D_5|\le N_0\Rightarrow e\) bounded [CG02] | All five vertices | Does not bound binary a |
| Fixed \(X\Rightarrow e\) bounded by (6) [CG08] | Fixed X | Does not prove fixed-X binary finiteness |
| Bounded total leaves L and internal exceptions K imply a,e bounded [prior formal/forest reduction] | Both L and K, chosen uniformly before the solution | Neither uniform child statement has been proved |
| Bounded mixed-vertex count plus the stipulated pure-height dispersion gives bounds [LR19] | The extra dispersion parameter | Fixed X controls mixed charge, not pure-height dispersion |
| Bounded nested grammar cost J implies a cap on the corresponding source [CG11] | Minimum allowed grammar cost | No universal grammar-cost bound |
| A controlled affine path cofactor gives an exponent/quotient cap [LR04] | Full off-path cofactor, not merely a fixed leaf | Fixed low leaf and fixed X do not bound that cofactor |
| Bounded leaves with fixed relevant affine-intercept prime support gives a finite S-unit reduction [LR02] | The extra fixed support | Bounded leaves alone does not fix it |
| A single relevant escaping ray is excluded [CG08, LR01] | Actual one-ray hypotheses | Several interacting rays or moving-parent limits remain |
| Bounded transfer controls suitable divisibility chains [LR29 and later quotient synthesis] | Genuine divisibility/comparability | Infinite prime extensions/antichains remain |

For the nested grammar theorem, CG11 explicitly defines a finite constant \(C_L\) through minimal signed \(2,5\)-unit relations and the ESS theorem. It warns that the cited count theorem is **not** an effective height bound. The general constant is unevaluated. The local fixed-X event recursion is effective in \(X,J\). These distinctions must be retained when reporting effectivity.

The leaf/exception reduction is already formal progress on an implication: a bounded-leaf child and a bounded-exception-at-fixed-leaf child imply H2. Its merged status must not be confused with proofs of those children. Conversely, old notes saying a particular PR was still open should not be presented as a current repository status without checking the later ledger entry.

### 4.1 Common invalid substitutions to avoid

* A lower bound on costs or the amount of mass passed to children is not an upper bound on the total available cost.
* A finite closure algorithm for each pair \((a,e)\) is not a uniform terminating enumeration of all pairs.
* Finite branching plus arbitrarily long prefixes may give an infinite branch; it does not exclude that branch. A theorem forcing the next event is not a bound on the number of events.
* Disjoint source roots in different genuine solutions do not imply disjoint descendants. Pairwise joint ordinary legality is an additional assumption in packing statements.
* A finite list of forbidden odd divisors does not stop an extension by a new sufficiently large prime.
* The pure-quotient classification does not imply that a positive-charge quotient has bounded prime index.
* A fixed low leaf does not bound all of its source-ancestor orders, path depth, side products, or affine intercept support.
* Abstract integer-forest countermodels lacking source-root equations are obstructions to proposed proof mechanisms, not counterexamples to H2.
* A statement proved under odd e must not be imported into the even-e part of the target.
* A coefficient or analytic constant supplied only by a non-effective theorem must not be called a computed explicit bound.

No counterexample to the original 41 proof or to the principal source-count/charged-prefix/weak-budget theorems was found in this targeted review. The concrete correction is the scope of the retained exponent \(2173610\): its local unresolved status cannot survive as a global E candidate once the old 41 exclusion is integrated.

## 5. Why a bound on a really gives finiteness

This bridge is complete and can be proved elementarily; it is not one of the remaining gaps.

Let a general unitary perfect integer have distinct prime-power blocks \(q_1,\ldots,q_k\), so
\[
\prod_{i=1}^k(1+1/q_i)=2.
\]
Unitary perfect integers are even: if an odd one existed, the valuation at 2 would force just one prime block, which would satisfy \(q+1=2q\), impossible. If \(a=v_2(n)\), each odd block contributes at least one power of 2, so \(k\le a+2\).

Fix \(k\le K\) and sort the blocks increasingly. For a prefix of length \(j<k\), write
\[
F_j=\frac{U_j}{V_j},\quad
U_j=\prod_{i\le j}(q_i+1),\quad V_j=\prod_{i\le j}q_i.
\]
The remaining factors exceed 1, so \(F_j<2\), and
\[
\frac2{F_j}-1=\frac{2V_j-U_j}{U_j}\ge\frac1{U_j}.
\]
On the other hand, telescoping the tail product and using that every tail subproduct is at most 2 gives
\[
\frac2{F_j}-1\le\frac{2(k-j)}{q_{j+1}}\le\frac{2K}{q_{j+1}}.
\]
Thus \(q_{j+1}\le2K U_j\). Starting with \(U_0=1\), this recursively bounds all blocks. For instance \(R_0=1\), \(R_{j+1}=R_j(2K R_j+1)\) bounds \(U_j\). There are only finitely many possible block tuples and hence finitely many integers.

Consequently \(a\le A\) implies finiteness, with \(K=A+2\). In particular H2 is equivalent to finiteness of **its own specified branch**. It is not by itself a proof of finiteness for every unitary perfect integer.

## 6. The ancestor branches needed for the original Erdős problem

The following is a complete list of the **interfaces on the inspected route** from the target to the original problem, including each sibling obligation. It is not a claim that every sibling remains open today. We inspected all H definitions and main implication signatures at ancestor revision `a281424dd2b3c2298ce896065a48a01f50f853e5`; the large ancestor proof bodies were not fully re-audited or rebuilt.

Let \(S=\{p:p\text{ is an odd prime and }p^2\mid n\}\). In A02/A03 the admissibility predicate is
\[
\mathcal A(S):\quad
(\forall z\in S,\ z\ge128,\ z\ge |S|+3)
\quad\text{and}\quad
\prod_{z\in S}\frac{z+1}{z-2-|S|}\le\frac{2101}{2097}.
\]

| Reduction interface | What its main theorem requires | Position of the present target |
|---|---|---|
| A01: \(\texttt{R1}\) | Squarefree odd-part classification; a bound on a in the non-squarefree odd-part sector | The current target lies inside the second child |
| A02: \(\texttt{R1.H2.R1}\) | A bound for nonadmissible S; a separate bound for admissible S with \(4\mid a\), \(3\mid n\), and the stated larger-admissible-set residue/exponent obstruction | The target lies inside the nonadmissible child |
| A03: \(\texttt{R1.H2.R1.H1.R1}\) | Sole repeated prime 3 with its residual exponent filters; sole repeated prime \(5\le z<2100\) with filters; at least two repeated odd primes with nonadmissible S | The target lies inside the middle child |
| A04: \(\texttt{R1.H2.R1.H1.R1.H2.R1}\) | Sole 5 at e=2; sole 5 at e=4; sole 5 at \(e\ge41\); sole \(7\le z<2100\), each with its stated filters | The target lies inside the \(e\ge41\) child |
| CG01: \(\texttt{...H3.R3}\) | The \(8\mid e\) child H1, with its additional dyadic/divisor-count restrictions; the \(8\nmid e\) child H2 of §1 | We are auditing only this final H2 |

A02's admissible-set sibling includes a quantified condition over every admissible finite prime superset of S: it must contain a \(2\bmod3\) prime dividing \(2^a+1\), and all its \(2\bmod3\) primes have even exponent in n. This is not the same as the two-source forest problem with sole repeated prime 5.

The sole-3 residual exponent list in A03 is \(e_3\in\{5,7,11,13,19\}\) or \(e_3\ge41\), with further odd-multiple exclusions recorded in the frozen interface excerpt. The sole-\(z\) branch extends to every prime \(7\le z<2100\), not only 5. The exact filters are preserved in the A03/A04 excerpts rather than silently omitted from a claim of equivalence.

The literature audit supplies additional mathematical information about some small-exponent siblings:

* Graham's squarefree odd-part classification gives \(6,60,87360\).
* The previously checked Hargrave versions report the \(\Omega(K)\le3\) classification \(6,60,90,87360\), including an author-reported unconditional Lean theorem. This removes a sole repeated 5 at exponent 2 in the stated mathematical classification; we did not independently rebuild that Lean development here.
* Hargrave's pure fourth-power and certain higher pure-power cases have computer-assisted results with stated Lean/computed inputs. Their exact status is recorded in `ancestor_order_hargrave_audit.md`; it must not be promoted to an independently verified kernel proof in this audit.
* Arbitrary exponent at 5 remains the relevant open scope in that audit. No blanket closure of the sole-3, every \(7\le z<2100\), admissible-set, or multiple-repeated-prime branches was established by our focused literature work.

Thus a claim to have “solved Erdős 1052” would have to account for those other branches or provide a different theorem covering the full original problem. Proving the present H2 alone would be meaningful but insufficient.

## 7. Verification and completeness statement

Fresh entire-text reads: CG01–CG11 (eleven original mathematical/source documents) and CG12 (the original exact verifier). Fresh ancestor checking: four full H-definition/main-signature interfaces, with the full proof bodies explicitly outside the fresh audit scope. The current ledger was searched for relevant entries; it was not reread in its entirety.

Executed:

* Original `prove_41()`, using isolated Python with the standard library only; receipt `completion_gap_41_original_replay.txt`.
* Small exact modular, row, and trial-primality checks on the retained local path; receipt `completion_gap_retained_path_check.json`. These are now redundant for its full-E exclusion.
* Git blob checks for newly saved immutable original texts and the original verifier; results are in `completion_gap_manifest.json`.

Not executed: a full Lean build; all prior report test suites; CG05's B/C dual certificates; a complete factorization of the large source \(2^{2173610}+1\); a fresh independent proof of Matveev or ESS. The root agent's independent 41 implementation is separately recorded by the root, not mislabeled as this agent's original-verifier run.

The requested general conclusion is therefore not available from the audited work. The mathematically exact missing obligations are U and B in (5), together with the other ancestor branches if the goal is the entire original problem. The completed integration is the all-e 41 exclusion and its consequences; the finite certificate supports that conclusion at unbounded prime labels because its tail bound is universal.

### Fresh upstream-definition check supplied by the root

The root separately retrieved upstream main `da357ed8b6655481d90960969bd376caa516496b` (root tree `3111d0eef2adff1fd70463d7d329ea92f1dc2daf`) and its R3 source blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`, saved as `completion_live_upstream_R3.lean`. The root reports that the full 26,452-byte source has a namespace/import refactor, while the H2 definition body agrees with the archived target after removing exterior whitespace. This corroborates the target statement, not the current proof status of every descendant. Retrieval of the large live proof/reduction subtrees did not complete. Therefore neither the ancestor table nor this check asserts that every listed sibling is still open, or that the exact live H2 descendant has been exhaustively searched for a completed proof. A current formal-conjectures file marked research-open is also not a substitute for that missing descendant-tree check.

## 8. Immutable source index

| ID | Original | Git blob | Fresh scope |
|---|---|---|---|
| CG01 | [Erdos1052/Research/legacy/erdos1052-source-budget-20261130/diagnostics/erdos1052-source-budget-20261130/pr_sources/upstream_R3_current.lean](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Research/legacy/erdos1052-source-budget-20261130/diagnostics/erdos1052-source-budget-20261130/pr_sources/upstream_R3_current.lean) | `a77959deb900d43fd863d50d8d7e69e0caca8fef` | Full text |
| CG02 | [Erdos1052/Research/2026-12-01/source-count-matveev/README.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Research/2026-12-01/source-count-matveev/README.md) | `0f38a768ede5f3cd0bdc607533ec8a12b9633991` | Full text |
| CG03 | [Erdos1052/Reports/stable-source-cores-20261205/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/stable-source-cores-20261205/PROOF.md) | `be7e7f6585e43989c027c27a02ad9328917d2ec1` | Full text |
| CG04 | [Erdos1052/Reports/supply-and-anchors-20261204/FIVE_REDUCTION.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/supply-and-anchors-20261204/FIVE_REDUCTION.md) | `09534dcbd6f780f3761399126979f299748a59ab` | Full text |
| CG05 | [Erdos1052/Research/undated/global-followup/erdos1052_global_followup_proof.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Research/undated/global-followup/erdos1052_global_followup_proof.md) | `44ede3b6859dab5d38731eff84aac547d54fc6b7` | Full text |
| CG06 | [Erdos1052/Reports/global-budget-20261204/GENERAL.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/global-budget-20261204/GENERAL.md) | `bd304ff48aab09b791f9e57c4a75dbaa547473b5` | Full text |
| CG07 | [Erdos1052/Reports/global-budget-20261204/README.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/global-budget-20261204/README.md) | `f88b7a9b8d59d9ff4ba61407438a5bff72bc0468` | Full text |
| CG08 | [Erdos1052/Research/2026-12-02/Recovered/charged_prefix/README.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Research/2026-12-02/Recovered/charged_prefix/README.md) | `139bed4737fd5a7913f190cd3b77bc71144889f7` | Full text |
| CG09 | [Erdos1052/Reports/global-budget-20261204/PSEUDOFOREST_BALANCE.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/global-budget-20261204/PSEUDOFOREST_BALANCE.md) | `fe863fea7806e36d9750491474843388b6649423` | Full text |
| CG10 | [Erdos1052/Reports/global-budget-20261204/ANCHORS.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/global-budget-20261204/ANCHORS.md) | `da00073195bb702366cc3147dde975dac37b41a9` | Full text |
| CG11 | [Erdos1052/Reports/nested-power-grammar-20261206/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/nested-power-grammar-20261206/PROOF.md) | `7731ae7af34443cd7611973997aca539bca5959b` | Full text |
| CG12 | [Erdos1052/Research/undated/global-followup/erdos1052_global_followup_verify.py](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Research/undated/global-followup/erdos1052_global_followup_verify.py) | `2d69926ddf36c2fe471e7ea3e2943d8b133c159a` | Full code; A replay |

### Ancestor interface sources

| ID | Original | Git blob | Fresh scope |
|---|---|---|---|
| A01 | [reductions/Erdos1052.erdos_1052.R1.lean](https://github.com/lefttosolve2/open-math-agents/blob/a281424dd2b3c2298ce896065a48a01f50f853e5/reductions/Erdos1052.erdos_1052.R1.lean) | `10c01c7ff558c9e08596993653aaa0a764ad4189` | H definitions and main interface only |
| A02 | [reductions/Erdos1052.erdos_1052.R1.H2.R1.lean](https://github.com/lefttosolve2/open-math-agents/blob/a281424dd2b3c2298ce896065a48a01f50f853e5/reductions/Erdos1052.erdos_1052.R1.H2.R1.lean) | `9a775dfe13dc1cb9b6a25ce9198272af8b55f882` | H definitions and main interface only |
| A03 | [reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean](https://github.com/lefttosolve2/open-math-agents/blob/a281424dd2b3c2298ce896065a48a01f50f853e5/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean) | `dd8a4a6af2d243cac340f70e7afbbe40cb9192bb` | H definitions and main interface only |
| A04 | [reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.lean](https://github.com/lefttosolve2/open-math-agents/blob/a281424dd2b3c2298ce896065a48a01f50f853e5/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.lean) | `f8a45ed409ecd994fdd0ad3d387956387a3cb379` | H definitions and main interface only |

### Earlier audits reused by reference

* `leaf_return_history.md` and `leaf_return_history_manifest.json`: 29 named original documents, with individual immutable hashes and read scopes. This audit reuses the findings in §§5.1–5.6, rather than claiming 29 fresh complete rereads.
* `ancestor_history_limit_forest.md` and `ancestor_history_read_manifest.json`: stable-label limit and escaping-supplier boundary.
* `ancestor_order_hargrave_audit.md`: version-specific published/computer-assisted/formalization status; no new Hargrave or DeBoer retrieval here.
* `leaf_return_concurrent_review.md`: fixed 61146aecd2d9cf42e0ea9f715bdae02a034bab4b audit of transition digit runs; no claim that its necessary run bound closes the pure-quotient or fixed-X gap.

