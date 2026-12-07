# General finiteness attempt: primary-source scope and the S-unit obstruction

2026-12-07 JST. Independent audit by `/root/continuation_audit`.

**Outcome.** No general finiteness theorem applicable to the assigned H2 statement was established in this continuation. In particular, no verified theorem was found that fixes only the exceptional odd prime power \(5^e\) and bounds \(a\) while allowing an arbitrary finite ordinary prime support. The analysis below concerns arbitrary supports; it adds no finite list of exclusions.

This note records what was read directly, the exact missing hypotheses in a proposed S-unit argument, and which properties of finite source forests survive a limit. It is not a proof that no applicable theorem exists anywhere in the literature, and it is not a proof of H2.

## 1. The exact general statement at issue

The target is

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.

Its complete literal premises are reproduced in [TARGET_H2.txt](TARGET_H2.txt); the source declaration has Git blob `b9ea54b770ec502f2dc5884bfa3e4178546b9985`. Its conclusion is a single uniform bound

\[
\exists A\in\mathbb N\quad\forall n\in\mathcal H,
\qquad v_2(n)\le A.
\]

The exact balance used throughout the research is

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p, \tag{E}
\]

where \(P\) is a finite set of distinct primes outside \(\{2,5\}\). The target has \(e\ge41\), includes even \(e\), and has additional literal congruence restrictions. None of these restrictions bounds \(|P|\) by an absolute constant already proved in this audit.

Write

\[
h(p)=v_2(p+1),\qquad w(p)=v_5(p+1),
\qquad M(p)=2^{h(p)}5^{w(p)}.
\]

Exact ordinary valuations give a unique-supplier forest and the factorization

\[
p+1=M(p)\prod_{q\in C(p)}q,
\]

where \(C(p)\) contains the ordinary prime divisors of \(p+1\). The scalar multipliers lie in \(\langle2,5\rangle\), but the labels \(p\) themselves do not thereby lie in this group. This distinction is central to Section 3.

## 2. Primary sources: what the available text actually supports

### 2.1 Evertse–Schlickewei–Schmidt

J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, **“Linear equations in variables which lie in a multiplicative group,”** *Annals of Mathematics* **155** (2002), 807–836, DOI [10.2307/3062133](https://doi.org/10.2307/3062133).

- [Publisher record](https://annals.math.princeton.edu/2002/155-3/p04)
- [Author preprint, full PDF](https://arxiv.org/pdf/math/0409604)

The introduction and Theorem 1.1 were read directly. For a fixed equation

\[
a_1x_1+\cdots+a_Nx_N=1,
\qquad (x_1,\ldots,x_N)\in\Gamma\subset(K^*)^N,
\]

with characteristic-zero \(K\), nonzero coefficients and finite tuple-group rank \(r\), the number of nondegenerate solutions is at most

\[
\exp\bigl((6N)^{3N}(r+1)\bigr).
\]

Nondegenerate means that no nonempty subsum on the left vanishes. Pages 808–810 explicitly retain dependence on both dimension and rank. Page 810 also distinguishes a scalar group \(\Gamma'\subset K^*\), of rank \(r'\), from its \(N\)-fold product, whose rank is \(Nr'\). These are fixed-equation finiteness statements, not bounds on the number of terms in arbitrary equations.

### 2.2 Graham

S. W. Graham, **“Unitary Perfect Numbers with Squarefree Odd Part,”** *Fibonacci Quarterly* **27** (1989), 317–322.

- [Full original journal PDF](https://www.fq.math.ca/Scanned/27-4/graham.pdf)

The complete six-page paper was read. Its theorem concerns \(2^m s\) with **all** of \(s\) odd and squarefree, and gives the three integers \(6,60,87360\). Its general argument works upward from Mersenne-prime leaves, partitions the support into ascent packets, and combines abundance bounds with special treatment of small leaves. It does not state a theorem for arbitrary fixed rational unitary abundancy or for an arbitrary fixed nonsquarefree odd kernel.

Consequently, \(2^a5^e\prod P\) with \(e>1\) does not meet its squarefree-odd-part hypothesis. Removing \(5^e\) changes the divisor equation; it does not create another integer satisfying Graham's hypotheses. Replacing its Mersenne-leaf argument by a proof for the leaves \(2^h5^w-1\) would require additional mathematics, not merely a change of notation.

### 2.3 DeBoer: a more precise access record

Jennifer DeBoer, **“Non-Existence of Certain Unitary Perfect Numbers,”** *Pi Mu Epsilon Journal* **9**, no. 9 (Fall 1993), 601–606.

- [Journal issue record](https://www.jstor.org/stable/i24336917)
- [Article record](https://www.jstor.org/stable/24339941)
- [Publisher's author-award record](https://www.pme-math.org/organization/andree.html)
- [Original issue PDF endpoint](https://www.pme-math.org/journal/issues/PMEJ.Vol.9.No.9.pdf)

The primary metadata verifies the article's identity. The original PDF and article-text endpoints did not return readable primary pages. A [third-party OCR transcription of the journal issue](https://studyres.com/doc/17884007/vol.-9-no-9---pi-mu-epsilon) was found and its relevant article portion was read. It explicitly describes the case \(2^m3^2s\) and the unique example \(90\). Its mathematics is affected by OCR errors; a complete independent verification against the primary page images is **not** claimed here.

No theorem from that inaccessible primary text is used as a dependency of this note. In particular, its title or the OCR transcription supplies no verified general fixed-\(5^e\) theorem.

### 2.4 Hargrave: inaccessible original record

The parent identified a December 2026 secondary report pointing to the following original records:

- [Zenodo version record 24713536](https://zenodo.org/records/24713536)
- [Zenodo all-versions record 24709184](https://zenodo.org/records/24709184)

Both direct record requests failed with tool internal errors. A single [record API metadata request](https://zenodo.org/api/records/24713536) also failed. Exact-identifier search returned secondary news/social references, but no readable primary manuscript or repository link was recovered. Therefore neither an applicability claim nor a formal-verification claim is made about those records. Inaccessibility is not evidence that the asserted partial results are false; it prevents using them as verified dependencies here.

## 3. Why the proposed fixed-rank S-unit argument does not finish H2

There are two different possible encodings, and neither has the fixed hypotheses required for the intended conclusion.

### 3.1 Encoding the ordinary labels

If the ordinary primes are themselves put into an S-unit group, the finite prime set must include the variable support \(P\). Over \(\mathbb Q\), distinct prime generators are multiplicatively independent. The rank consequently grows with \(|P|\). Fixing the sole repeated odd prime, or fixing its exponent, does not bound this rank.

This is not a small technical loss. An absolute bound on \(|P|\) is already a finiteness parameter that the assigned task has not supplied.

### 3.2 Encoding only the multipliers

Each multiplier \(M(p)\) belongs to the scalar rank-two group

\[
\Gamma'=\{2^u5^v:u,v\in\mathbb Z\}.
\]

For \(N\) independently varying multiplier coordinates, however, the direct-product group \((\Gamma')^N\subset(\mathbb Q^*)^N\) has rank \(2N\). A smaller subgroup could be used only after its rank is actually proved smaller. No such uniform-rank description of all admissible growing forests was obtained here.

More fundamentally, the forest supplies an unbounded number of coordinates and recursive equations. Eliminating ordinary labels recursively uses

\[
p=M(p)\prod_{q\in C(p)}q-1.
\]

The number of variables, the number of expanded monomials, and the resulting polynomial structure need not remain fixed when the forest grows. A theorem for each individual finite equation does not make the union over arbitrary forests finite. Bounded total five-charge does not bound the number of pure multipliers \(2^{h(p)}\).

### 3.3 A positive rank-one countermodel to the unrestricted-arity inference

For every integer \(k\ge1\),

\[
\boxed{1=\sum_{i=1}^{k}2^{-i}+2^{-k}.} \tag{1}
\]

All \(k+1\) terms belong to the same scalar rank-one group \(\langle2\rangle\). Every term is positive, so no nonempty subsum vanishes. Thus finite scalar rank and nondegeneracy alone place no upper bound on the arity of these positive relations.

**Proof.** The finite geometric sum is \(\sum_{i=1}^k2^{-i}=1-2^{-k}\). Adding the final term proves (1); positivity proves nondegeneracy. \(\square\)

The final term repeats one earlier value. ESS does not prohibit repeated coordinates. The example is only a countermodel to the unrestricted S-unit inference; it is not a prime forest, not an exact (E) solution, and not a counterexample to H2. Any application exploiting distinct prime labels must supply the additional argument that uses that restriction.

### 3.4 A solution-count bound is not a moving-coefficient height bound

Even with fixed arity and rank, a uniform bound on the **number** of solutions for each coefficient tuple does not bound the largest solution over an unrestricted family of coefficient tuples. For example, the equation

\[
2^{-j}x=1,\qquad x\in\langle2\rangle,
\]

has exactly one solution, \(x=2^j\), for every \(j\). Those solutions have unbounded height.

Therefore a forest-dependent coefficient encoding requires control of the coefficient family as well. Calling the coefficients “fixed” within one forest does not fix them uniformly over all candidate forests. A moving-coefficient theorem would require its own stated hypotheses, including any height, coprimality or exceptional-set conditions; none are automatic from (E).

## 4. Why compactness and rational product limits do not supply the missing theorem

The earlier research already supplies reciprocal-tail bounds and pointwise subsequence methods. Such bounds can justify passage from finite products to a product over a limiting prime support. They do not by themselves exclude a rational value for that infinite product.

For fixed \(e\), the exact equation gives

\[
\prod_{p\in P}\left(1+\frac1p\right)
=\frac{2\cdot5^e}{5^e+1}\frac{2^a}{2^a+1}.
\]

If \(a\to\infty\), the right side tends to the fixed rational number \(2\cdot5^e/(5^e+1)\). Proving that no limiting forest with the required prime and valuation structure can have that value would be a substantive additional theorem. No verified primary theorem with precisely this conclusion was found.

Several tempting shortcuts fail:

1. **Finite rational-prefix obstructions do not exclude rational infinite limits.** Nonzero gaps for each fixed prefix may shrink as its denominator grows.
2. **An irrationality theorem for one unary ray does not prove irrationality of a product of several ray limits.** Multiplication does not preserve irrationality in that way. Branching and an unbounded number of leaves also require separate treatment.
3. **Pointwise support convergence does not imply a nested sequence of supports.** It controls each fixed cutoff, not the direction or source-scale rate of all support changes.
4. **The source boundary can escape in a limit.** A fixed label can have parents whose labels tend to infinity. The limiting vertex then has no visible parent even though it was not shown to be an actual divisor of \(2^{a_j}+1\). Binary-source order restrictions on actual roots cannot automatically be transferred to such limiting roots.

The last point is a statement about what convergence establishes, not a claim that a hypothetical divergent family of (E) solutions has been constructed. Downward closure and uniqueness among surviving parents can pass to the limit; the existence and identity of a surviving supplier need additional proof.

## 5. The inherited bounded-complexity theorem retains a genuine hypothesis

The local primary source `assigned_h2_live_R2.lean`, blob `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6`, states `ForestCore.bounded_complexity` for exact (E), with explicit upper bounds on the actual leaf count and the actual number of internal rows with \(M(p)\ne2\).

Its conditional conclusion is not at issue here. The present inspection of the source-gap and critical-interval interfaces found no way to remove either input merely by fixing the repeated odd prime. A full reproof of that inherited result is deliberately not duplicated in this note. No local Lean run was made.

The remaining research must establish an unconditional restriction on arbitrary admissible forests, or a different general theorem that directly controls their exponents. Neither additional finite exclusions nor the fixed-rank label applied to a growing S-unit system establishes that restriction.

## 6. Review status

- Fresh primary reads: Graham's complete paper; ESS introduction, Theorem 1.1 and the explicit scalar/tuple rank discussion.
- DeBoer: primary bibliographic identity plus an OCR transcription; no verified primary-page proof dependency.
- Hargrave: original record and metadata inaccessible; no theorem imported from secondary reports.
- Mathematics established in this note: the exact parameter mismatch in the proposed S-unit application and the elementary countermodels (1) and the moving-coefficient example.
- No new arbitrary-support finiteness proof, no H2 proof, no remote mutation, and no proof submission.

The correct conclusion is that these candidate general arguments remain incomplete. Their missing assertions must be proved before they can be used to claim the requested uniform bound.
