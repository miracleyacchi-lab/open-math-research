# Independent review: exact dyadic valuations along source paths

Date: 2026-12-06 JST. Reviewer: literature_audit subagent. No repository edits or publication were made by this reviewer.

## 1. Reviewed artifact and verdict

The complete `PROOF.md` in `research/Erdos1052/Reports/source-path-dyadic-valuation-20261206/` was read, including Sections 0–8, the general A,B formulation, the threshold algorithm, the prime-path restriction, the source-root order argument, and the fixed-X corollary.

Initially reviewed snapshot: 16007 bytes; SHA-256 `f458593386b0c8388f9dae22aa434bee68fcafbf9ab68d3d978f23a87dad8075`. Final reviewed snapshot, after the sharp exact-E example was added: 16840 bytes; SHA-256 `acc8b4f1b6a0a026a85e9b9065aa212bde7dfb9852b99b2c78cc67a5fad9c0bc`.

**Final verdict: the universal mathematical arguments in Sections 1–6, the added sharp exact-E example, and the elementary boundary/charge arguments in `LIMIT_SUPPLIERS.md` pass independent review. No correction is required.** The scope statements correctly leave the odd part of the source order, fixed-X escape, H2, and Erdős #1052 unresolved. The final `HISTORY_AUDIT.md` and `LIMIT_SUPPLIERS.md` have now also been read. Section 8 below records the completed follow-up, including its precise source and verification boundaries.

The finite checker was independently written without reading or importing either the root agent's checker or the other reviewing agent's checker. Its results are finite tests, not a substitute for the proof and not Lean verification.

## 2. Independent derivation of the exact recurrence

Assume q≥3 odd, all C_i positive odd, all h_i≥1, and initially A,B positive odd with B≤A. Each forward label satisfies

\[
p_i=2^{h_i}C_ip_{i-1}-1>p_{i-1}\ge3.
\]

The invariant B≤A is retained by the reverse operation because

\[
B'=(A+B)/2^{v_2(A+B)}\le(A+B)/2\le A\le AC.
\]

At a reverse step, the residual is

\[
Ap_i-B=2^{h_i}AC_ip_{i-1}-(A+B).
\]

The first term has valuation exactly h_i because A,C_i,p_{i-1} are odd. The second has valuation t_i. Unequal valuations therefore give exactly min(h_i,t_i). Equal valuations extract exactly 2^{t_i} and produce the updated residual. This supplies the independent invariant

\[
Ap_m-B=2^{\sum_{i>j}t_i}(A_jp_j-B_j)
\]

while every exponent above j agrees with its critical value. Thus the first mismatch formula is valid for all lower choices, without primality or a bound on h_i.

The terminal residual r=A_0q−B_0 is positive and even, with

\[
r\ge A_0(q-1)>0.
\]

Consequently K≥σ+1, whereas every mismatched vector has valuation at most σ. This proves uniqueness of the maximizing vector. The critical vector depends on the odd cofactors and initial A,B but not on q.

For each integer 1≤ell≤σ, choose the unique partial-sum block from the top containing ell. A mismatch below t_j realizes an interior value of this block; the choice h_j=t_j+1 realizes its upper endpoint. This proves every claimed value in the spectrum and proves that no value strictly between σ and K occurs.

Boundary m=0 is correctly handled: σ=0, there is one empty exponent vector, the spectrum is the singleton {v_2(Aq−B)}, and the threshold test reduces to its terminal condition. Neither a valuation of zero nor a missing optimizer occurs.

## 3. Threshold test and weighted upper bound

For a remaining threshold L>t_i, every mismatch gives valuation at most t_i, so h_i=t_i is necessary. For 1≤L≤t_i, the cases h_i<t_i, h_i=t_i, and h_i>t_i show that the exact necessary and sufficient condition is h_i≥L. No lower exponent affects that decision. Thus Corollary 3 is an exact valuation predicate, including all boundary equalities.

There is a direct product proof of Theorem 4 in addition to the manuscript's valid induction. The reverse A-value before step i is

\[
A_i=A\prod_{j>i}C_j.
\]

Since 2^{t_i}≤A_i+B_i≤2A_i,

\[
2^\sigma\le2^mA^m\prod_{j=1}^m C_j^{j-1}.
\]

Also 2^{v_2(r)}≤r<A_0q=Aq\prod C_i. Therefore

\[
2^K<2^mA^{m+1}q\prod_{i=1}^mC_i^i.
\]

Every valuation is at most K, giving the claimed strict bound. The strict inequality comes from B_0>0; it remains strict for m=0. The lower-to-upper indexing is essential for the weights i and is consistently used in the manuscript.

## 4. Primality restriction

If a label on the critical vector is composite, the unique integer maximizer cannot be an all-prime path. All prime paths therefore lie in the lower part of the complete spectrum and satisfy v_2(p_m−1)≤σ. There is no implication that the other spectrum values are attained by primes.

The example q=7,m=2,C=(1,1) checks exactly: the critical labels are 7,13,25, σ=2, K=3. The displayed alternate vector (1,3) produces 7,13,103 and valuation one at its endpoint. For C_i=1, the formulas p_i*=1+2^i(q−1) and K=m+v_2(q−1) follow directly. If q is prime, the proper multiple at i=ord_q(2) is a valid stopping argument for the critical path, not a bound for all possible paths.

## 5. Source-root and fixed-X consequences

For an odd prime p dividing 2^a+1, let a=2^ku with u odd. The order of 2 modulo p divides 2a but not a, so its 2-adic part is exactly 2^{k+1}. Since the order divides p−1, k+1≤v_2(p−1).

When k≥2, this already gives p≡1 mod8. The supplementary law for 2 then makes 2 a quadratic residue modulo p, and its order divides (p−1)/2. Thus k+2≤v_2(p−1), as stated. The restriction k≥2 matters: p=3,a=1 and p=5,a=2 disprove a general extra-bit claim for k=0 and k=1 respectively.

The small source-root restriction v_2(p+1)≤2 is also correct. An even a makes −1 a square modulo p and forces p≡1 mod4, hence v_2(p+1)=1. If any root had p≡7 mod8, the order of 2 would divide the odd integer (p−1)/2, contradicting its even order. These facts constrain the top row only; applying them to an arbitrary internal row would be unjustified, and the manuscript does not do so.

For C_i=5^{w_i}J_i, with J=∏J_i and ∑w_i≤X,

\[
\prod_i C_i^i
=5^{\sum iw_i}\prod_iJ_i^i
\le5^{mX}J^m.
\]

Combining this with the order bound gives equations (14) and (15), including their strict inequalities and the m=0 convention. The meaning of J as immediate ordinary side children is correctly distinguished from full descendant subtrees.

The repository's archived low-leaf order-hull proof, blob `49a21298152e46df46599c2c61aff25384e79395`, was retrieved for this review. Its explicit large-exponent conclusion supplies a leaf in a finite set when X is bounded; after a subsequence q can be held fixed. Since every actual binary source root has the same 2-adic order part 2^{k+1}, the displayed inequality applies to the actual path from any selected low leaf to its source root. Thus k→∞ with bounded X and q forces unbounded path length or unbounded J. A family with a→∞ and bounded k is not affected by this argument. The manuscript expressly preserves that distinction.

## 6. Prior-work boundary

The separate primary-source audit in `LITERATURE_AUDIT.md` establishes that Hargrave v2/v6 already contains fixed-w five-source finiteness, w=X matching, uniform tails, exact diagonal configurations, the profinite source-root observation, a fixed-K cap/merge normal form, and irrationality of a single infinite binary prime-chain invariant. The new report cites that overlap and does not claim a new proof of those results.

The valuation recursion itself is elementary. This review checks its correctness and its difference from the listed inspected results; it does not assert worldwide priority. No claimed finite bound for actual path depth, immediate side products, or the odd component of the true source order follows from the new theorem.

## 7. Reproducible finite checks

Files:

- `review_check.py`
- `review_check.json`

Run with `python review_check.py`. The script uses only the standard library and exact integer arithmetic. It constructs the endpoint directly from the forward recurrence and compares its valuation to the reverse-recursion prediction.

| Suite | Range and purpose | Results |
|---|---|---|
| Original A=B=1 | q=3,5,7,9,11,13; m=0..3; C_i∈{1,3,5,7,9}; h_i=1..5; also critical vectors and constructed spectrum witnesses | 936 families; 97,656 exponent vectors; 3,930 spectrum witnesses; PASS |
| General A,B and threshold | A∈{1,3,5,7,9}; all positive odd B≤A; q∈{3,5,7}; m=0..2; C_i∈{1,3,5}; h_i=1..4; thresholds 1..K+2 | 585 families; 7,065 exponent vectors; 51,403 exact threshold comparisons; PASS |

The second suite was limited to the additional general A,B and threshold statements in the full draft. No large optional search was performed. The checker does not certify primality, full source completion, an E solution, or any universal result by exhaustion.

Hashes:

- checker SHA-256: `2f814a8d353e3070627c640df313703b14006475ebd67ca58e20e51dc8d22e42`.
- result JSON SHA-256: `8abc9969c5b7dbe4c64f0c79d7d96dd5ceb293bc6b4d8a48d84cf1bc839b843d`.

**Mathematical verdict for the initial reviewed snapshot:** PASS for the valuation theorem and source-path consequences in Sections 1–6. No requested formula needs weakening. The subsequent boundary-document review is completed in Section 8. No independent Lean certification is claimed.

## 8. Final follow-up: sharp exact-E example and limiting suppliers

The final follow-up read both of the newly supplied companion documents in full:

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| `HISTORY_AUDIT.md` | 13040 | `b4ed4021f15a9fad19cb2a26a67d5b7766f873215b075a8bdec604736f9aef0f` |
| `LIMIT_SUPPLIERS.md` | 14704 | `121fbde8c9a4d1b6904fbd1a7196e0eb5979161d2db27174313b3e656857f45e` |

### 8.1 Sharp example from E(18,4)

For q=3 and (C_1,C_2)=(1,5), the reverse steps give t_2=1, then (A_1,B_1)=(5,1), then t_1=1 and (A_0,B_0)=(5,3). Thus σ=2, r=12 and K=4. The spectrum is exactly {1,2,4}. The critical labels 3,5,49 do not form an ordinary-prime path, both because 49 is composite and because the intermediate label 5 is excluded from ordinary labels in the source setting.

The actual vector (h_1,h_2)=(2,1) yields

\[
11=4\cdot3-1,\qquad109=2\cdot5\cdot11-1,
\qquad v_2(109-1)=v_2(108)=2.
\]

Also 2^18+1=5·13·37·109. Direct integer substitution with

\[
P=\{3,7,11,13,19,37,79,109,157,313\}
\]

confirms the exact E equation at (a,e)=(18,4). Hence the local prime-path ceiling σ=2 is attained by an actual binary source path. Its a has v_2(a)=1, consistent with the boundary of the additional-bit order restriction. No source root in this fixed local family can have v_2(a)≥2. The manuscript correctly calls this a control outside H2, not a new H2 solution.

### 8.2 Finite components and the three ancestry cases

For every stable vertex, all ordinary children are fixed smaller prime factors of its successor. They therefore occur in all sufficiently late hosts, and their row multiplicities are fixed. Two finite parents in the limit would coexist in a late host, contrary to unique supply. Thus downward closure and at most one parent hold in the limit.

A connected component with a finite root consists of descendants of that root: along the unique undirected path from the root, an upward turn would require a second parent. Its labels are therefore bounded by the root, so the component is finite. Conversely, a finite component has a maximal label and therefore a root. This proves the finite-component assertion without assuming that the root was a true source root in the hosts.

In a rootless component, every vertex has a parent. Upward chains strictly increase and are infinite. The upward chains from any two vertices merge because their finite connecting path in a tree has a common highest ancestor. An infinite simple ray cannot turn downward and then turn upward again without repeating an edge or using a second parent; an entirely decreasing tail would be finite. Thus all infinite rays merge into the same end. Each vertex has finite degree because its children are prime factors of one finite integer, so this is also the ordinary locally finite graph notion of one end.

A stable true source root has no ordinary parent in every sufficiently late host. Its finite intrinsic descendant tree is therefore an entire component both in the limit and in sufficiently late hosts. This justifies the characterization of the stable core C and the disjointness of the three listed cases.

### 8.3 Moving parents

If a finite limit component root r lies outside C, its stabilized source-root status is false while its membership is true. Its supplier must therefore be an ordinary parent in every sufficiently late host. For a fixed bound B, there are only finitely many possible parent labels at most B. None belongs to the limiting support, since that would give r a finite parent. Each is eventually absent, and the finite union of their exceptional initial segments is still finite. Hence the actual parent s_j(r) eventually exceeds every B: s_j(r)→∞.

If a finite parent does belong to the limit, it occurs in all sufficiently late hosts and uniqueness makes it the actual parent there. This proves the local stabilization/escape alternative. No nesting of whole supports or stabilization of source root sets outside the core was assumed. The warnings that different limit components may reconnect at moving ancestors and that limit roots need not be source roots are warranted; the note does not claim construction of such a family of H2 solutions.

### 8.4 Quantized five-charge loss

Every finite stabilized prefix has total five charge at most K, so monotone passage over prefixes gives

\[
W_\infty=\sum_{D_\infty}w_p\le K.
\]

Since the summands are nonnegative integers, only finitely many are positive and W_∞ is an integer. Choose B_0 above that finite set. For fixed B≥B_0, a sufficiently late host has exactly the limiting prefix through B and therefore prefix charge W_∞. Its total charge is K, so its charge above B is exactly κ=K−W_∞.

This proves all the stated consequences: κ=0 stabilizes the entire charged vertex set; κ>0 leaves at most κ extra charged vertices, with total charge κ, and their minimum label tends to infinity after removal of the fixed charged set. The assertion is for every fixed cutoff followed by a sufficiently late host; it does not interchange the cutoff and sequence quantifiers. Abundance convergence alone does not force κ=0, and the manuscript correctly refuses that inference.

For an escaping parent row

\[
s_j(r)+1=2^{h_j}5^{w_j}rJ_j,\qquad0\le w_j\le K,
\]

one has 2^{h_j}J_j≥(s_j(r)+1)/(5^Kr)→∞. Thus bounded heights imply J_j→∞, while unbounded heights admit a subsequence tending to infinity. The text states this as a necessary cost rather than a bound, which is correct.

### 8.5 Prior results and audit scope

The abundance convergence argument correctly uses the existing uniform tail before passing from stabilized prefixes to the full product. Its proof that the limiting support is infinite is valid: the largest ordinary prime of a finite nonempty support survives in the reduced denominator, incompatible with T=5^X/2^Y. The empty support gives product one and is excluded as well.

The original unrestricted prime-ray report, blob `a1a10db15bbd25d4c8230ed0fe81f08b15b26b96`, was retrieved during this follow-up. It expressly proves the finite-leaf, rational-product corollary requiring at least two infinite connected components. The companion notes attribute that conclusion to prior work. Its application to D_∞ is appropriate: finite leaves imply finitely many components and branching vertices, and finite five charge leaves only pure binary unary rays sufficiently high. If leaves are instead infinite, only finitely many have positive five charge, leaving infinitely many Mersenne-prime leaves. These alternatives are global, while escaping finite attachments may coexist with them; the note makes that distinction correctly.

`HISTORY_AUDIT.md` accurately preserves the scope differences relevant to this review, including source counts versus leaf counts, path side products versus full-source cofactors, and mathematical arguments versus finite checks or Lean builds. Its reference to the extra-bit order inequality only for k≥3 is a weaker valid historical statement, not a conflict with the new proof's valid k≥2 range. This reviewer did not independently re-read all twelve earlier reports listed by the history auditor; no such additional archive-wide audit is claimed here.

**Final publication review verdict:** PASS for the final `PROOF.md`, the sharp E(18,4) control, and the elementary ancestry and κ arguments in `LIMIT_SUPPLIERS.md`. The previous pending boundary-document qualification is resolved. No formula correction or additional large computation is needed. The original H2 and general finiteness problem remain open, as all three documents state.

## 9. Japanese README scope check

The final Japanese README was read. Reviewed snapshot: 12460 bytes; SHA-256 `2d755538b4218529a31d30cfc46ceb38ba16fcc5b2cb408305eb24c720eb9648`.

Its distinction between a=v_2(n) and k=v_2(a) is explicit and correct. It formulates the exact maximum over integer paths, then separately removes the isolated maximum for all-prime paths when the critical path contains a composite. It identifies Hargrave's Lean classification as author-reported and says that no independent Lean build was performed here. It leaves bounds for m and J, the odd part of a, fixed-X escape, and H2 unproved. The finite checks are distinguished from the universal proof.

The initially observed exponent typo in the displayed weighted product was corrected to C_i^i. The paper's repeated-part notation K was also explicitly distinguished from this report's maximum-valuation K. Both corrections were re-read in the final file. README scope review: **PASS**.
