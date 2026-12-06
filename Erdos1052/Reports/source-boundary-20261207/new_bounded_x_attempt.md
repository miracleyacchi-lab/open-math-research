# Fixed five-source comparison and the remaining bounded-X obstruction

**Reviewer:** `/root/literature_audit`  
**Reference main:** `ebd5421a47a724ae046024115785a43621d8e9f3`  
**Status:** M = elementary paper proofs and applicability audit; C = exact auxiliary checks; OPEN = unrestricted bounded-X finiteness, H2, and Erdős #1052. No new general finiteness proof is claimed. No Lean proof was run.

This report updates the earlier bounded-X completion audit using the subsequently saved direct-root-charge, leaf-retention, switch-corrected-phase, and minimum-source-step manuscripts. The fixed-phase lemma, root-product comparison, and frontier recurrence below are elementary consequences of the existing exact source/forest identities. They are recorded to make the remaining gap precise, without a literature-priority or independent-method claim. In particular, the frontier recurrence overlaps the existing cut/frontier and global digit formulations.

## 1. Definitions and the exact bounded-X question

Let `a,e >= 1` and let P be a finite set of distinct primes outside `{2,5}` satisfying

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

An **ordinary prime** means a prime other than 2 or 5. The exponent of any ordinary prime on the right of (E) is at most one. Consequently each ordinary prime in P has exactly one supplier: one of the two sources `2^a+1`, `5^e+1`, or one row `p+1`. Each supplying ordinary factor has exponent one. For an ordinary factor q of `p+1`, `q <= (p+1)/2 < p`; thus the rows form two disjoint finite complete source forests D2 and D5, with edges from a parent to its ordinary successors.

For a set S of vertices put

\[
F(S)=\prod_{p\in S}\frac{p+1}{p},\qquad
H(S)=\sum_{p\in S}v_2(p+1),\qquad
W(S)=\sum_{p\in S}v_5(p+1).
\]

For each row write

\[
p+1=2^{h(p)}5^{w(p)}J(p),
\]

where J(p) is the product of its distinct ordinary children. Define

\[
c=v_5(2^a+1),\qquad X=c+W(D2),\qquad Y=H(D5).
\]

The exact valuation and component identities are

\[
H(P)=a,\qquad c+W(P)=e,
\]

\[
(1+2^{-a})F(D2)=\frac{5^X}{2^Y}=:T,
\qquad
(1+5^{-e})F(D5)=\frac2T. \tag{1}
\]

The existing reduction gives `X>=1`, `Y=floor(log_2(5^X))`, and `1<T<2`. These statements and the five-side bound

\[
e\le 5^X\bigl(X+\lfloor\log_5(3X)\rfloor\bigr) \tag{2}
\]

are inherited; see [1]. In a hypothetical bounded-X sequence with unbounded a, (2) permits extraction of fixed e. The intrinsic closure of `5^e+1` is then fixed. This report asks whether the exact identities impose a new upper bound on a after that extraction. They do not yet do so.

The exact H2 target adds further restrictions, including `e>=41`; even e is allowed. Here a is the exponent of 2 in the candidate integer, whereas `v_2(a)` is a different quantity. All elementary pair lemmas below apply already to (E), without the additional H2 congruence filters.

## 2. Fixed e freezes the entire five side and the phase

**Lemma 1.** For any two exact balances (E) with the same e, their five-source forests D5 are identical. Their X,Y,T are also identical. There are no colour switches among retained labels.

**Proof.** The ordinary factors of the fixed integer `5^e+1` are the true five-source roots. For any such prime p, the ordinary factors of `p+1` are fixed, and so are their successors. This recursive closure has no choice. An exact balance guarantees that the recursion is finite and obeys ordinary multiplicity one. Therefore the complete intrinsic forest D5 is determined by e alone.

It follows that `Y=H(D5)` is fixed. The total five-valuation gives

\[
X=c+W(D2)=e-W(D5), \tag{3}
\]

so X, and hence T, are fixed as well. Any label in the old D5 remains in this same fixed D5. A retained old binary label cannot enter the new five forest because the two colours are disjoint at either endpoint. QED.

The lemma does not require containment of the supports. For an arbitrary pair with common e, the only possible genuine losses occur on the binary side. In particular, equal phase does not itself control their sizes.

### 2.1 The recent comparison theorems degenerate in this case

In the notation of the switch-corrected-phase report [4], both switch sets are empty, the correction K is 1, and `T'/T=1`. Thus its corrected ratio Q is exactly 1. The nonzero separation inequalities in that report explicitly exclude this case. Setting their nonzero separation parameter to zero would be an invalid application.

The minimum-source-step report [5] requires `e' != e` and an asymptotic sequence

\[
\min(a\log2,e\log5)\longrightarrow\infty.
\]

At fixed e, the first premise is false and the second quantity is bounded by `e log 5`. Its moving-gcd lemma also requires both coordinate heights to be comparable with its diverging scale. A fixed coordinate `5^e` does not satisfy that premise. In particular the character supported only on the fixed coordinate already has bounded height, so the argument excluding every exceptional small-height character cannot be reused unchanged.

This is an audit of the stated hypotheses of [5], not a fresh primary-source audit of Grieve–Wang or a criticism of its application in [5]. No new external Diophantine theorem is invoked here.

## 3. A fixed-c nested pair has pure new rows, but not necessarily a complete pure difference

Suppose two exact balances have common e and

\[
P\subsetneq P',\qquad D=D2\subsetneq D'=D2'.
\]

The second containment follows from Lemma 1. Let `V=D'\setminus D`. Since every row has `h(p)>=1`, the total 2-valuation gives

\[
\Delta:=a'-a=H(V)>0. \tag{4}
\]

The five-valuation gives

\[
c'-c=-W(V)\le0. \tag{5}
\]

Therefore c is nonincreasing along a fixed-e inclusion chain. The recovered global 41 corollary [7] gives `c<=1` for every (E). Even without this strengthening, a bounded nonnegative integer c can drop only finitely many times. After passing to a suffix with c fixed,

\[
W(V)=0,
\qquad p+1=2^{h(p)}J(p)\quad(p\in V). \tag{6}
\]

Every **new row** is pure. However an ordinary child of a new row can be an old source root. That root then ceases to be a source root, while its old descendant tree remains intact. Thus V need not be downward closed, and calling it a complete pure quotient forest would omit a required hypothesis.

The exact abundance of the difference is also fixed:

\[
F(V)=\frac{1+2^{-a}}{1+2^{-a'}},\qquad
0<F(V)-1<2^{-a}. \tag{7}
\]

In particular each new p satisfies `p>2^a`. This is a lower bound on the size of new rows, not an upper bound on their number, depth, or final source exponent.

## 4. Exact product of old roots that acquire new parents

Let `R_a` denote the set of true ordinary roots of the old binary source and let `R_a'` denote the new one. Thus

\[
\prod_{p\in R_a}p=\frac{2^a+1}{5^c},\qquad
\prod_{p\in R_a'}p=\frac{2^{a'}+1}{5^c}
\]

for a pair as in §3 with common c. All factors in these products are distinct, by ordinary unique supply.

**Lemma 2.** In such a pair, an old binary label can acquire a new parent only if it was an old true source root. The product of the old roots which remain true source roots is

\[
R_{\rm stay}
=\frac{\gcd(2^a+1,2^{a'}+1)}{5^c}. \tag{8}
\]

If `v_2(a)=v_2(a')` and `g=gcd(a,a')`, then

\[
R_{\rm stay}=\frac{2^g+1}{5^c},\qquad
R_{\rm consumed}=\frac{2^a+1}{2^g+1}. \tag{9}
\]

If `v_2(a)!=v_2(a')`, then c=0, every old root acquires a new parent, and

\[
R_{\rm stay}=1,\qquad R_{\rm consumed}=2^a+1. \tag{10}
\]

Here “consumed” refers only to acquisition of a new supplying parent; no old vertex is deleted.

**Proof.** If an old label already had an old parent, that parent's row remains present. A second supplying parent or a new source would violate ordinary multiplicity one. Hence an old nonroot remains a nonroot with the same parent. An old root either remains a root or acquires a parent, and the parent cannot be old because that would already have duplicated supply at the first endpoint. By Lemma 1 it cannot move into the five forest. An old root remains a binary source root exactly when it divides the new binary source. Taking products of the common ordinary prime factors proves (8).

For completeness, the exact integer gcd identity is

\[
\gcd(2^a+1,2^{a'}+1)=
\begin{cases}
2^g+1,&a/g\text{ and }a'/g\text{ both odd},\\
1,&\text{otherwise}.
\end{cases} \tag{11}
\]

Write `a=gu`, `a'=gv`, with `gcd(u,v)=1`. If u,v have different parity, any common odd divisor n would give
`2^{guv}=(-1)^v=(-1)^u mod n`, forcing `n|2`, hence n=1. If both are odd, choose integers r,s with `ru+sv=1`. Their sum is odd. Since 2 is invertible modulo the common odd divisor n,

\[
2^g=(2^{gu})^r(2^{gv})^s\equiv(-1)^{r+s}=-1\pmod n.
\]

Thus every common divisor divides `2^g+1`; the reverse divisibility follows because u,v are odd. This proves (11), including prime-power multiplicities. Both quotients are odd precisely when the dyadic valuations of a,a' agree. Substitution in (8) gives (9). If they differ, the source gcd is 1, so common c must be zero, proving (10). QED.

**Corollary 2.1 (nondivisibility requires large old-root consumption).** If the dyadic valuations agree but `a` does not divide `a'`, then

\[
\boxed{R_{\rm consumed}>2^{a-g-1}\ge2^{2a/3-1}.} \tag{12}
\]

Indeed a/g is an odd integer greater than one, hence at least three. Also `2^g+1<2^{g+1}` and `2^a+1>2^a`. This proves both inequalities. No bound on a branching number, height, leaf count, or prime order is used.

**Corollary 2.2 (exact component-retention criterion).** In a fixed-c pair, no old root acquires a new parent if and only if `a'/a` is an odd positive integer. For a strict pair it is an odd integer greater than one.

In fact, `R_consumed=1` in (9) forces g=a, and (10) cannot give `R_consumed=1`. Conversely an odd multiple gives g=a and (9) gives no consumption. When this criterion holds, every old component remains a complete component. A new row cannot have an old child, and V is precisely the complete closure of the ordinary roots of the source quotient `(2^{a'}+1)/(2^a+1)`. It has zero charge by (6), so the inherited zero-charge quotient classification applies.

If the exponents are not in that odd-multiple relation, (12) or (10) describes what must happen instead. It is not a contradiction: the consumed root labels remain internally in D', and the existing theory has no universal upper bound on the new ancestry carrying them. This is exactly why the odd-multiple quotient theorem does not close all support inclusion chains.

## 5. The exact pure frontier recurrence and its limitation

Keep a fixed-c pair. List the new vertices increasingly as `p_1,...,p_N`. At stage i, the old forest plus the first i new vertices is downward closed: every child is smaller than its parent. Every ordinary child of p_i is a root of the preceding stage, because its unique final parent is p_i and has not yet been added.

Let R_i be the product of the current ordinary frontier roots, with `R_0=(2^a+1)/5^c`. Let

\[
h_i=v_2(p_i+1),\qquad J_i=\prod_{q\text{ child of }p_i}q,
\qquad M_i=5^cR_i.
\]

Then `J_i|R_{i-1}` and `p_i=2^{h_i}J_i-1`, giving

\[
M_i=2^{h_i}M_{i-1}-K_i,\qquad
K_i=5^c\frac{R_{i-1}}{J_i}\in\mathbb Z_{>0}. \tag{13}
\]

Every K_i is odd. The endpoints and total row charge are

\[
M_0=2^a+1,\quad M_N=2^{a'}+1,\quad
\sum_i h_i=\Delta=a'-a.
\]

Unrolling (13) therefore gives the exact identity

\[
\boxed{
\sum_{i=1}^N K_i\,2^{\sum_{j>i}h_j}=2^\Delta-1.
} \tag{14}
\]

This identity includes new leaves (`J_i=1`) and arbitrary branching. It is not restricted to a path. The empty pair has N=Delta=0 and gives `0=0`; strict pairs have N>=1 and Delta>=1.

For the genuine exact pair `(a,e)=(2,1)->(6,1)`, the new rows are 7 then 13. Here `c=1`, the frontier values are `5->35->65`, the two K_i are both 5, and (14) is `5*2+5=15=2^4-1`.

The equality is a useful way to expose the remaining arithmetic task, but not a new complexity bound. Its coefficients contain products of unused current roots. Neither their heights relative to a nor the number of terms is uniformly bounded by X. In particular, no small-height hypothesis needed for a moving-coefficient gcd theorem follows merely from (14). The old roots quantified in (12) are precisely among the factors that may pass through this recurrence.

## 6. Update to the earlier completion audit

The following distinctions are essential when integrating the newer reports.

| Class or additional premise | Present status |
|---|---|
| Fixed true-source core with zero residual charge `X-X_core=0` | Closed by the inherited zero-charge quotient theorem; see [1]. |
| Odd a, bounded X, with all charged labels stabilized (`kappa=0`) | Closed by the newer **direct true-source-root** charge theorem [2], without a leaf or nesting hypothesis. |
| Odd-a inclusion chain with bounded X | Closed by [2]; at most K exponent primes ever occur when `X<=K`, and their multiplicity budget is bounded. |
| Odd-a approximate inclusion plus a bound at the bottoms of lost paths | Closed conditionally by [2,3]. Neither premise is automatic. |
| General even-a fixed-X inclusion chain | Not closed by this audit. Old roots may acquire new parents as in §4. |
| Arbitrary incomparable bounded-X supports with positive residual charge | Not closed by this audit. Neither inclusion nor the required loss rate is proved. |

The older warning that `kappa=0` need not imply zero residual charge in a stable **true-source** core remains logically correct: a fixed charged vertex can have moving source ancestors. What has changed is that [2] separately excludes this configuration when a is odd, because the relevant charge can be witnessed directly at the actual source roots. That stronger conclusion must not be extended to even a without a proof.

The prior charged-order reduction `a*2^{v_2(a)}<=B^2`, where B bounds the half-orders of charged true-source roots, still identifies a sufficient missing input; see [1] and its primary references. A bound on their number is not a bound on B. Verifying an individual prime row also does not verify its entire descendant closure, the other source roots, or the exact balance.

The uncoloured-core reconstruction theorem [6] gives an exact integer trigger involving a common divisor core and a controlled residual product. Fixed e makes one part of that trigger easier, but the required binary common-divisor or small-loss conditions remain unproved for an arbitrary antichain of exponents. No claim of automatic reconstruction is made here.

## 7. What remains unproved

No argument in this report establishes any of the following necessary bridges:

1. Eventual support containment, or the quantitative approximate-inclusion rate, for every bounded-X sequence.
2. A bound on charged true-source-root half-orders in terms of X.
3. An upper bound on the ancestral resource that can consume the large old-root product in (12).
4. A contradiction for every rational limit abundance with multiple rays or infinitely many leaves.

The fixed-e phase comparison does not settle these: its corrected gap is exactly zero. The minimum-source-step theorem does not settle them: its two relevant growth premises fail. The complete pure quotient classification does not settle them: a general pure row difference can contain old children and need not be a complete quotient closure. These are specific missing hypotheses, not numerical uncertainty.

Therefore **no bound A(K) on a for all bounded-X H2 candidates has been proved in this continuation.** Even a proof of bounded-X finiteness alone would still leave the unrestricted-X branch of the original H2 target.

## 8. Exact checks and provenance

`new_bounded_x_check.py` uses only Python's standard library, exact integers, and `Fraction`. It checks the complete ordinary closures and exact equation for the three known controls `(2,1),(6,1),(18,4)`; all have `e<41` and are outside H2. The sole proper common-e pair among these controls is `(2,1)->(6,1)`, and its phase, root product, frontier recurrence and weighted sum (14) are all checked.

Separately, it checks (11) for all `1<=a,a'<=64` (4096 integer pairs), and the product identities in 1206 increasing pairs with common `c<=1`. Among them 518 have equal dyadic valuations and nondivisible exponents, and 597 have different dyadic valuations. These are **arithmetic identity checks**, not 1206 admissible forests or exact E pairs. The genuine controls contain no nondivisible-exponent common-e pair. General validity of §4 comes from the proof, not that finite box.

Result: **PASS**, recorded in `new_bounded_x_check.json`. The report and source manifest record exact source blob hashes and local SHA-256 hashes. The minimum-source-step primary moving-gcd paper was not freshly re-audited in this continuation because no valid new application survived the fixed-e hypothesis check. No exhaustive rereading of all historical material is asserted.

### Source references

[1] [Previous bounded-X completion audit](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/completion-audit-20261207/completion_bounded_x.md), blob `530e96de21bdb9acbf98930b0ba62717bdfb0b00`. Re-read in full this continuation; primary references inside it are inherited scope records, not all newly fetched.

[2] [Direct root charge](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/direct-root-charge-20261207/PROOF.md), blob `652d9ceabfa8fdd846d8c893754ab13c0fa8bf72`.

[3] [Leaf retention](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/leaf-retention-20261207/PROOF.md), blob `733adf96dd25a25f38c630ac31d9194cddb0b665`.

[4] [Switch-corrected phase](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/switch-corrected-phase-20261207/PROOF.md), blob `25c53d80eae160fc79f466a1c9d624d512fd5bf5`.

[5] [Minimum source step](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/minimum-source-step-20261207/PROOF.md), final blob `4056e28ae6d5eace9b61b936004694cd539ffeb2`.

[6] [Joint uncoloured core](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/joint-uncoloured-core-20261206/PROOF.md), blob `88de6c29a73a5d4a4c954007ccd0268c449a20da`.

[7] [Recovered global 41 theorem and all-exponent corollary](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/completion-audit-20261207/GLOBAL_41_COROLLARY.md), blob `9b00d4ca1e86c4c9a71f7ea67e71c291bd06cc15`.

**Final assessment:** the frozen-phase and old-root comparison are rigorous, useful scope reductions. They do not exclude positive-residual-charge binary escape. General bounded-X finiteness, H2, and the original Erdős problem remain OPEN.
