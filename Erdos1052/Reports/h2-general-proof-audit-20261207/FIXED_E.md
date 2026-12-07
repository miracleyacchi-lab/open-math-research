# General fixed-e proof attempt: compactness, source defects, and the unresolved prime-forest step

2026-12-07 JST. Author of this audit: /root/even_source.

**Outcome.** The attempted general proof does not establish fixed-\(e\) finiteness or the assigned H2. This note gives the complete compactness argument available from the inherited uniform tail estimate, records the integer source condition that is lost by a bare limit argument, and checks two proposed ways of recovering that condition. Neither supplies the missing contradiction. No additional finite congruence or Fermat-level exclusion is proposed or computed.

The target remains
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2,
with the unchanged declaration in [TARGET_H2.txt](TARGET_H2.txt), source blob b9ea54b770ec502f2dc5884bfa3e4178546b9985. In particular, the literal target includes even \(e\), requires \(e\ge41\), and requires \(8\nmid e\). The general arguments below assume only positive exact balance and therefore do not drop the even-\(e\) cases.

The source of the current continuation is the parent's fresh ledger snapshot 1d8d5ef96ff339b070869aad66f2cd9834e98cf3. The parent subsequently reported concurrent snapshot f878857e0c374dac38c4733d2475de5b6b08f431, which includes termination of bounded-\(X\) nested chains with at most two additions per step; that restricted case is not left open here. Earlier overlap was checked against the locally cached ledger and the saved proof/audit files. The old original manuscripts named below were not all fetched again; this is a targeted proof-attempt audit, not an assertion of a new archival reproof or literature-wide priority.

## 1. The precise fixed-e setting

Let \(a,e\ge1\), and let \(P\) be a finite set of distinct primes other than 2 and 5. The exact equation is

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

For every ordinary prime \(q\), the right-hand valuation is either zero or one. Hence all ordinary factors of every source and every successor \(p+1\) belong to \(P\), occur without multiplicity, and have a unique supplier. Writing

\[
p+1=2^{h(p)}5^{w(p)}\prod_{q\in C(p)}q
\]

defines the complete ordinary child set \(C(p)\). Children are smaller than parents. The source forests \(D_2,D_5\) are therefore intrinsic and disjoint. Set

\[
F(S)=\prod_{p\in S}\left(1+\frac1p\right),\quad
H(S)=\sum_{p\in S}h(p),\quad
W(S)=\sum_{p\in S}w(p).
\]

At fixed \(e\), recursively factoring \(5^e+1\) and its ordinary successors fixes \(D_5\). The recursion terminates because labels decrease. If repeated supply occurs, there is no exact solution for that \(e\). Otherwise, every actual solution with this \(e\) has the same \(D_5\). Define

\[
Y=H(D_5),\qquad V=W(D_5),\qquad X=e-V,\qquad
T=\frac{5^X}{2^Y}.
\]

For every actual endpoint,

\[
H(D_2)=a-Y,\qquad c+W(D_2)=X,\quad c=v_5(2^a+1),
\]

\[
\boxed{F(D_2)=\frac{T}{1+2^{-a}}.} \tag{1}
\]

The complete five-source forest is nonempty: the odd part of \(5^e+1\) is greater than one and is coprime to 5. Thus \(Y\ge1\). The two source identities give \(1<T<2\), so \(X\ge1\). These inherited facts hold without the H2 residue filters and without a bound on leaves, roots, depth, or support size.

The task is to rule out a sequence of such endpoints with the same \(e\) and \(a_j\to\infty\), while allowing the supports \(D_{2,j}\) to be incomparable.

## 2. Compactness really does give an infinite genuine-prime limit

This section makes explicit what follows from the inherited uniform forest-tail estimate, whose elementary proof is included. It does not assert a new finiteness theorem.

### 2.1 The inherited tail input

For every complete ordinary forest \(S\) with exact rows and unique supply, and every integer \(b\ge1\), the inherited estimate [TAIL] is

\[
\boxed{\sum_{\substack{p\in S\\p>2^b}}\frac1p
\le E_b:=\frac{2b^2+6b+8}{2^b}.} \tag{2}
\]

It does not require \(F(S)<2\), bounded charge, or bounded leaves.

**Proof.** Choose one child at every internal vertex. The chosen edges partition the finite forest into disjoint paths, one starting at each leaf \(\ell\). Along each path,
\[
p_{\rm parent}-1\ge2(p_{\rm child}-1).
\]
If \(p_0\) is the first label above \(2^b\), subsequent labels satisfy
\[
p_j-1\ge2^j(p_0-1).
\]
Consequently the reciprocal tail of this path is at most \(2/(p_0-1)\). Since \(p_0-1\ge2^b\) and \(p_0-1\ge\ell-1\ge(\ell+1)/2\), it is at most
\[
\frac4{\max(2^b,\ell+1)}.
\]
Distinct leaves have distinct pairs \((h,w)\) with \(\ell+1=2^h5^w\), \(h\ge1,w\ge0\). For \(m=h+w\) there are at most \(m\) such pairs, and \(2^h5^w\ge2^m\). Summing over all possible pairs gives
\[
4\left(\frac{b(b+1)}{2\,2^b}+\sum_{m>b}\frac m{2^m}\right)
=\frac{2b^2+6b+8}{2^b}.
\]
This proves (2). In particular,
\[
\boxed{\log F(\{p\in S:p>2^b\})\le E_b\longrightarrow0.} \tag{3}
\]
There is no assumed upper cutoff on possible vertices. \(\square\)

### 2.2 Extraction and continuity

Suppose that an actual sequence at fixed \(e\) has \(a_j\to\infty\). Enumerate the ordinary primes and repeatedly pass to an infinite subsequence on which membership of the next prime is constant. Taking the diagonal subsequence produces a set \(D_\infty\) such that every fixed finite initial interval of primes eventually has the same membership in \(D_{2,j}\) and \(D_\infty\).

The following properties pass to this limit by finite witnesses:

1. If \(p\in D_\infty\), all ordinary children of \(p\) belong to \(D_\infty\), because they form a fixed finite set and every sufficiently late endpoint contains \(p\).
2. Two distinct parents cannot supply the same ordinary child. Such a violation would occur at every sufficiently late endpoint containing those two parents.
3. Labels remain genuine primes and remain disjoint from the fixed five-source forest.
4. \(W(D_\infty)\le X\). Otherwise a finite set of charged vertices would already have total charge greater than \(X\), contradicting their joint presence in a late endpoint.

In particular, only finitely many charged vertices survive in the limit. Equality of the total charge is not established; some charged vertices may escape to infinity.

For fixed \(b\), put

\[
C_{2^b}=D_\infty\cap[1,2^b].
\]

Every finite initial interval in \(D_\infty\) is downward closed and has unique supply. Applying (2) to these finite intervals and passing to increasing intervals proves the same reciprocal tail bound for \(D_\infty\); in particular its infinite abundance product converges. Once the membership data below \(2^b\) have stabilized, (3) gives

\[
\left|\log F(D_{2,j})-\log F(D_\infty)\right|
\le2E_b. \tag{4}
\]

First let \(j\to\infty\) and then \(b\to\infty\). By (1),

\[
\boxed{F(D_\infty)=T=\frac{5^X}{2^Y}.} \tag{5}
\]

No leaf, width, or depth bound was needed.

### 2.3 The limit cannot be finite

If \(D_\infty\) were finite, its abundance would have odd reduced denominator, since every denominator in
\[
\prod_{p\in D_\infty}\frac{p+1}{p}
\]
is odd. The number \(5^X/2^Y\) has even reduced denominator because \(Y\ge1\). This contradicts (5).

Consequently the compactness route really produces an **infinite downward-closed support of genuine ordinary primes**, with unique parent supply, bounded total five-charge, and rational abundance \(T\). An infinite component need not have a largest label or a top root; only each individual vertex's downward descendant tree is finite.

This conclusion is the inherited limit obstruction already underlying [AC] and earlier fixed-transfer arguments. It is not itself a contradiction.

## 3. The exact source condition on every finite closed prefix

Here is the integer information that a bare rational-limit statement omits.

Let \(C\) be a finite downward-closed binary prefix contained in an actual endpoint. Let \(R(C)\) be the product of the roots of this finite prefix, with \(R(\varnothing)=1\). Put

\[
k=Y+H(C),\qquad K=X-W(C),\qquad
\boxed{\Delta(C)=5^K R(C)-2^k.} \tag{6}
\]

Ordinary cancellation gives

\[
F(C)=\frac{2^{H(C)}5^{W(C)}}{R(C)},
\]

so

\[
\boxed{\Delta(C)=2^k\left(\frac{T}{F(C)}-1\right).} \tag{7}
\]

Since \(F(C)\le F(D_2)<T\), the defect \(\Delta(C)\) is a positive integer. It is odd, because \(5^K R(C)\) is odd and \(k\ge Y\ge1\). Also

\[
\gcd(\Delta(C),R(C))=1,
\]

since each ordinary root dividing \(R(C)\) is coprime to 2 and reduces (6) to \(-2^k\) modulo that root.

For a complete actual binary endpoint,

\[
R(D_2)=\frac{2^a+1}{5^c},\quad
K=c,\quad k=a,
\]

and hence

\[
\boxed{\Delta(D_2)=1.} \tag{8}
\]

These are specializations of the inherited common-core defect identities [CD], also written out in the earlier [fixed-e audit](https://github.com/miracleyacchi-lab/open-math-research/blob/3c9178b1cbebfa557e17265c89e1b718721bf726/Erdos1052/Reports/one-sided-overlap-20261207/continuation_audit_fixed_e.md). They are not claimed as new source identities.

For the limit prefixes \(C_B=D_\infty\cap[1,B]\), equation (7) and (5) imply only

\[
\frac{\Delta(C_B)}{2^{Y+H(C_B)}}\longrightarrow0. \tag{9}
\]

This does not give a bound on the positive integers \(\Delta(C_B)\), does not force \(\Delta(C_B)=1\), and does not identify these prefixes as actual full solutions. The denominator in (9) is also growing. The condition at the finite endpoints, (8), cannot simply be carried to each prefix of an infinite limit.

Conversely, when a finite ordinary-prime forest \(C\), disjoint from the fixed \(D_5\), has its complete rows, \(W(C)\le X\), and \(\Delta(C)=1\), it reconstructs an exact endpoint: set \(a=Y+H(C)\) and \(c=X-W(C)\). Equation (6) is precisely
\[
2^a+1=5^c R(C).
\]
The two source factorizations, unique ordinary supply, and the total 2- and 5-valuations then give (E). This is the same inherited source-reconstruction mechanism. The issue is the number of such finite terminal forests, not whether the terminal equation can be written down.

## 4. An integer-descent attempt fails: the exact update law

Suppose a new ordinary prime \(p\) is attached above a subset of the current roots. Let \(Q\) be the product of those child roots, where \(Q=1\) means a new leaf, and suppose its complete row is

\[
p+1=2^h5^w Q,\qquad w\le K.
\]

No additional old root may divide the row, and the new label must be a new ordinary prime. With \(R=R(C)\), the new prefix has

\[
R'=\frac{R}{Q}(2^h5^wQ-1),\quad
k'=k+h,\quad K'=K-w.
\]

Substitution into (6) gives the exact recurrence

\[
\boxed{\Delta'=2^h\Delta-5^{K-w}\frac{R}{Q}.} \tag{10}
\]

This is an elementary expansion of the inherited defect identity. Only extensions with \(\Delta'>0\) can remain below the target and admit an actual completion. Fixed \(e\) bounds the total number of steps with \(w>0\), but leaves all pure steps \(w=0\) available.

The defect is **not** a decreasing positive-integer quantity. This failure already occurs between two known genuine exact endpoints, so it cannot be repaired by claiming that the example lacks primality.

Take \(e=1\). Its fixed five-source forest is \(\{3\}\), so \(Y=2\), \(X=1\), and \(T=5/4\). Consider the three closed binary prefixes

\[
\varnothing,\qquad \{7\},\qquad \{7,13\}.
\]

Their exact rows are \(7+1=2^3\) and \(13+1=2\cdot7\). All are genuine-prime forests, disjoint from \(\{3\}\), with zero five-charge. The defect data are

| Prefix | \(H(C)\) | \(R(C)\) | \(\Delta(C)\) |
|---|---:|---:|---:|
| \(\varnothing\) | 0 | 1 | \(5-4=1\) |
| \(\{7\}\) | 3 | 7 | \(35-32=3\) |
| \(\{7,13\}\) | 4 | 13 | \(65-64=1\) |

Thus (10) gives

\[
1\xrightarrow{\,h=3,Q=1\,}3
\xrightarrow{\,h=1,Q=7\,}1. \tag{11}
\]

The first and last prefixes reconstruct the actual solutions \((a,e)=(2,1)\) and \((6,1)\), namely 60 and 87360. The intermediate prefix is not a full solution. Both actual endpoints are outside H2 because \(e=1\).

This control invalidates two proposed assertions: “the source defect decreases under every admissible pure extension” and “with binary row charge fixed at zero and direct source charge \(c=1\), defect 1 cannot be reached again.” It does not construct an infinite family and does not disprove fixed-\(e\) finiteness.

## 5. Exact source precision does not automatically give precision on each branch

The source equation has more information than an unspecified rational limit. That information should be retained. But an additional sign hypothesis is required before it can control individual normalized branch coordinates.

### 5.1 The valid one-sided implication

Let \(x_i,\alpha_i>0\), \(1\le i\le r\), with

\[
\prod_i\alpha_i=L,\qquad
\prod_i x_i=L(1+\varepsilon),\qquad \varepsilon\ge0.
\]

If every \(x_i\ge\alpha_i\), then

\[
1\le\frac{x_i}{\alpha_i}
\le\prod_j\frac{x_j}{\alpha_j}=1+\varepsilon,
\]

and therefore

\[
\boxed{0\le x_i-\alpha_i\le\alpha_i\varepsilon.} \tag{12}
\]

Nested pure rays provide exactly this one-sidedness: appending more pure rows subtracts additional positive binary terms from the normalized endpoint, so finite endpoints approach their limits from above. The earlier nested-ray and weighted-monomial reports [NR], [WM] use this structure explicitly.

Arbitrary local convergence of incomparable finite supports does not establish \(x_i\ge\alpha_i\) for every coordinate. Agreement through a fixed prefix is not agreement through the complete endpoint; later rows can differ on either side of the limiting binary expansion. Even extracting coordinatewise monotone subsequences would not guarantee that all coordinates decrease rather than some increasing and others decreasing.

### 5.2 A symbolic counterexample to the precision-transfer step

For every odd \(s\ge3\), set

\[
A_\pm(s)=2^s\pm2^{(s+1)/2}+1.
\]

These are positive odd integers, and

\[
\boxed{A_-(s)A_+(s)=2^{2s}+1.} \tag{13}
\]

Indeed, expanding the product gives
\[
(2^s+1)^2-2^{s+1}=2^{2s}+1.
\]

They are coprime: a common divisor is odd and divides
\[
A_+(s)-A_-(s)=2^{(s+3)/2},
\]
so it is one.

Normalize by \(x_\pm=A_\pm(s)/2^s\), and write

\[
u=2^{-(s-1)/2},\qquad v=2^{-s}.
\]

Then \(u^2=2v\), \(x_\pm=1\pm u+v\), and

\[
x_-x_+=1+2^{-2s}. \tag{14}
\]

Both coordinates tend to 1, but \(x_-<1<x_+\), and

\[
|x_--1|=u-v,\qquad |x_+-1|=u+v.
\]

Their individual errors have order \(2^{-s/2}\), whereas the exact source-product error is \(2^{-2s}\). The linear errors cancel. Thus product precision at the full source scale does not imply individual-coordinate precision, even for coprime odd integer endpoints with an exact plus-power source factorization.

The distinguished factor 5 does not resolve this algebraic issue. For \(s\equiv1\pmod8\), \(s\ge9\), and \(5\nmid s\), one has \(5\mid A_+(s)\) and \(5\nmid A_-(s)\). Also
\[
2^{2s}+1=4^s+1\equiv5s\pmod{25},
\]
so this source has exactly one factor of 5. Therefore \(A_-(s)\) and \(A_+(s)/5\) are coprime odd integers neither divisible by 5, with product \((2^{2s}+1)/5\). Their normalized product approaches \(1/5\) with relative error \(2^{-2s}\), while the normalized coordinates still approach their limits from opposite sides with errors of order \(2^{-s/2}\).

**Exact limitation of this counterexample.** Primality of these factors is not asserted. Their complete prime descendant forests are not constructed. No fixed-\(e\) exact solution or infinite H2 family is asserted. The example disproves the algebraic implication from exact source precision and endpoint coprimality to coordinate precision. It does not disprove a stronger theorem using all genuine-prime forest constraints. Identity (13) itself is inherited signed-source algebra, not a new factorization theorem.

## 6. Why finite-width ray arguments and König's lemma do not finish the general proof

First, no uniform width bound has been derived here from bounded total five-charge. It counts charged vertices, while pure leaves and pure branching are uncharged. The actual R2 exceptional count includes pure internal rows with \(h\ge2\). The accompanying [structural note](https://github.com/miracleyacchi-lab/open-math-research/blob/cd7dafecbcc52349802cba1409487c51bbd2b4cb/Erdos1052/Reports/h2-further-proof-20261207/FIXED_E_STRUCTURE.md) identifies the exact remaining pure rows and the inherited parity restrictions. Those restrictions do not bound their number.

Second, even under an extra finite-width assumption, irrationality or transcendence of individual ray limits does not contradict a rational product of several of them. The nested-ray paper already proves strong proper-subproduct conclusions while explicitly retaining a rational full product. The weighted-monomial paper also excludes many other relations without excluding the full source relation. Those conditional results cannot be promoted to general finiteness by dropping their nesting hypothesis.

Third, excluding an infinite nested chain of **full solutions** would not by itself imply that there are only finitely many full solutions. The logical point can be seen in a locally finite binary prefix tree: the words
\[
1,\ 01,\ 001,\ 0001,\ \ldots
\]
are infinitely many terminal nodes, no two extending one another. The tree has the infinite branch \(000\cdots\), but that branch contains none of these terminal nodes.

This is a graph-theoretic illustration, not a proposed prime forest. It shows the inference that fails. In the present setting, an infinite family of terminal forests satisfying \(\Delta=1\) can yield an infinite branch of common prefixes; those prefixes need not themselves satisfy \(\Delta=1\). To use König's lemma for termination, one must rule out every infinite branch of extendible genuine-prime prefixes, rather than only infinite chains of terminal solutions. The rational limit in Section 2 is what such a branch supplies.

## 7. Existing obstruction examples and what they do not prove

Several older reports had already tested relaxed versions of this approach:

- [AC] constructs nonalgebraic forest generating functions with rational values at the relevant evaluation point in integer-labelled relaxed models. A rational value does not imply that the generating function is algebraic or rational.
- [FS] supplies rational-limit models surviving any preselected finite collection of ordinary-prime screens. Their labels can be composite and can share untracked ordinary factors. They are not actual prime forests or exact solutions.
- [IP] gives an unbounded exact integer-labelled two-source family at fixed \(e=44\), with exact local successor equations and charge bookkeeping. Its labels fail primality and ordinary-prime coprimality, and its binary valuation is outside H2. It is not a counterexample to H2. It already shows that exact source equations plus integer-label identities alone are insufficient.

No new version of these relaxed models was sought here. Their role is to prevent the loss of genuine primality and prime-by-prime unique supply in a purported proof. They do not establish that the corresponding rational limit is possible for a genuine infinite prime forest.

## 8. The remaining mathematical step

The compactness route reaches the following concrete object:

\[
\begin{gathered}
D_\infty\text{ is an infinite downward-closed support of genuine primes},\\
\text{ordinary supply is unique},\qquad W(D_\infty)\le X,\\
F(D_\infty)=5^X/2^Y,\qquad
D_\infty\cap D_5=\varnothing.
\end{gathered}
\]

Its finite closed prefixes satisfy the positive odd-defect identity (6), and each such prefix occurs inside actual finite completions whose defects equal one. The required contradiction must use these genuine-prime and completion conditions.

The attempts above do not provide that contradiction:

- Uniform reciprocal tails establish continuity, but do not prohibit the rational value.
- No uniform bound on pure complexity has been derived here from a fixed charge budget.
- The integer defect is not a decreasing invariant.
- Source-product accuracy does not control every coordinate without a sign or cancellation argument.
- Full-solution antichain results do not exclude infinitely many terminal branches.
- Individual-ray irrationality does not rule out the rational full product.

No verified general theorem supplying the missing rational-value or completion obstruction has been found in this continuation. Graham's squarefree-odd-part classification does not cover an arbitrary fixed repeated factor \(5^e\); the separate literature reviewer has rechecked that scope. A fixed-rank S-unit theorem cannot be invoked after silently allowing the number of ordinary factors or tuple coordinates to grow.

Thus there is presently no proof here of an automatic bound on the actual exceptional count, no proof of fixed-\(e\) finiteness, and no proof of H2. The purpose of this continuation is to identify the precise unproved inference in the general argument, rather than replace it with further finite exclusions or another assumed count bound.

## Sources and inherited scope

The following are immutable archive references. Where only the cached ledger and a saved audit were reread in this continuation, that fact is stated above; no new formal acceptance is inferred.

- **[TAIL] Uniform forest-tail estimate.** Local primary [TAIL.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/joint-uncoloured-core-20261206/TAIL.md), exact local Git blob 9efd3effeb28c1540141b1e8b034da6642640035, with the same elementary derivation reread in [general_X_attempt.md](UNBOUNDED_X.md). Section 2 reproduces the proof needed here. The older weighted-alphabet report was also consulted during the attempted route, but its much larger constants are not needed.
- **[CD] Common-core defect.** [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/e3b246a146a636c761b9871c8e15ffaa22dd4554/Erdos1052/Reports/common-core-defect-20261206/PROOF.md), blob 6183af817abe906866896fb9758e2a2c5e240e5d. Used for source-defect continuity and reconstruction; the fixed-\(e\) specialization was reread locally in continuation_audit_fixed_e.md.
- **[AC] Analytic component limits.** [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/31b137f2c39a9e1c282d1d0aecabf2912a20a892/Erdos1052/Reports/analytic-component-limits-20261206/PROOF.md), blob eec2f3c343a851d86e4c74d7029743b4c892fd8f. Its rational-value obstruction and scope were checked against the cached ledger.
- **[FS] Finite-sieve rational-limit models.** [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/19ae969ce3c5ddca87a7c1156bf173ab6dd4dfb7/Erdos1052/Reports/finite-sieve-limit-20261206/PROOF.md), blob 071ea927a9c51c9ef15cc65152ecc1c55f46a191. The relaxed-model qualification is essential.
- **[IP] Exact integer-labelled padding.** [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/79d2c132bcb8d13f7adf653a89ad3ff894b36694/Erdos1052/Reports/exact-integer-padding-20261205/PROOF.md), blob 387397e27a419134fb8fd9772b06551f395bc012. Its exact balance is not a prime-label or H2 example.
- **[NR] Nested-ray monomial relations.** [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/c4655f42ef8be3820ae2f25014c8a13a1fc1d6c3/Erdos1052/Reports/nested-ray-monomial-20261206/PROOF.md), blob 543f5fcca4dd31d041533875b46153da9b47d016. Nesting and bounded leaves are additional hypotheses.
- **[WM] Weighted monomial relations.** [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/7866913a47d8d1f8e58ab940358199e2039d2f63/Erdos1052/Reports/weighted-monomial-relations-20261207/PROOF.md), blob 7972433074d42820ea9965874503df5765acccd5. Its conditional relation exclusions do not rule out the full rational product.
- **Existing R2 complexity theorem.** Saved source [assigned_h2_live_R2.lean](https://github.com/lefttosolve2/open-math-agents/blob/b0e885d2487d6f824fbab8460b0bae887e1bb635/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean), blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6. Its actual hypotheses are bounded leaves and bounded internal non-two multipliers; neither is removed by fixing \(e\).

No remote mutation, additional exclusion catalogue, or new Lean invocation was performed for this note.
