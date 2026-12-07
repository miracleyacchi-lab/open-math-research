# Exact assigned H2: proof audit and the remaining uniformity obligation

Date: 2026-12-07 JST.

**Status:** the assigned H2 is not proved. This document contains complete elementary proofs of the normalizations and an explicit equivalent cardinality-bound formulation. These are a reconstruction of the proof boundary, not a claimed solution, a new finiteness theorem for H2, or a Lean-checked proof of H2.

## 1. Exact target and current-source check

The assigned identifier is

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.

Its page is <https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2>.

The live upstream reduction was fetched from `lefttosolve2/open-math-agents`, observed main head `b0e885d2487d6f824fbab8460b0bae887e1bb635`. The R3 file has Git blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`. Its `def H2` body is identical, after trimming only exterior whitespace, to the previously archived declaration `b9ea54b770ec502f2dc5884bfa3e4178546b9985`.

The declaration is included verbatim in `TARGET_H2.txt`. Its conclusion is

\[
\exists A\in\mathbb N\quad\forall n\in\mathcal H,\qquad v_2(n)\le A. \tag{H2}
\]

Here \(\mathcal H\) means exactly the class satisfying every premise of the archived declaration. In particular:

* \(n\) is unitary perfect.
* For a prime \(p\ne2\), \(p^2\mid n\) holds exactly for \(p=5\).
* \(e=v_5(n)\ge41\), and if \(e\) is odd then \(e\equiv1\pmod6\).
* For \(d\in\{5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38\}\), \(e\not\equiv d\pmod{2d}\).
* With \(a=v_2(n)\), \(a\not\equiv3,5\pmod6\), \(a\not\equiv5\pmod{10}\), and \(a\not\equiv7\pmod{14}\).
* For \(r\in\{2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32\}\), \(a\not\equiv2^r\pmod{2^{r+1}}\).
* \(8\nmid e\), and none of \(11497,18013,11071\) divides \(e\).

The parameter \(a=v_2(n)\) is not \(v_2(a)\). The dyadic filters allow \(v_2(a)\in\{0,1,20,24\}\cup\{33,34,\ldots\}\), before other conditions are used. Even \(e\) is included. A proof only for odd \(e\), or with an extra support-growth assumption, is not a proof of H2.

The additional upstream reductions were also fetched:

* `...R3.H2.R1.lean`, blob `15d8d9ae762ee7d4d472a24b849e3a423ded2bfc`: an odd/even split. Its main theorem requires its two hypotheses.
* `...R3.H2.R2.lean`, blob `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6`: a reduction to bounded actual leaf count and, for each leaf bound, bounded actual internal exception count. Its main theorem also requires both hypotheses.

Neither implication supplies its hypotheses. No exhaustive claim about all upstream descendants or a live signed-in assignment lease is made. The direct public problem page was unavailable; a subsequent upstream request hit a rate limit and further upstream API calls were stopped.

## 2. The exact integer balance

Let \(\sigma^*(n)\) be the sum of all unitary divisors of \(n\). A divisor \(d\mid n\) is unitary when \(\gcd(d,n/d)=1\). Unique prime factorization gives

\[
\sigma^*\left(\prod_i p_i^{b_i}\right)=\prod_i(p_i^{b_i}+1).
\]

An odd unitary perfect integer cannot exist. Indeed, if \(n>1\) is odd with \(k\) distinct prime factors, then \(2^k\mid\sigma^*(n)=2n\), hence \(k=1\). The equation would then be \(p^b+1=2p^b\), impossible for \(p^b>1\). Also \(n=1\) is not unitary perfect. Thus \(a\ge1\).

For \(n\in\mathcal H\), all prime factors outside \(2,5\) have exponent exactly one. Therefore there is a finite set \(P\) of distinct primes outside \(\{2,5\}\) such that

\[
n=2^a5^e\prod_{p\in P}p,
\]

and unitary perfection is exactly

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

For any finite ordinary-prime set \(S\), define

\[
F(S)=\prod_{p\in S}\frac{p+1}{p},\quad
H(S)=\sum_{p\in S}v_2(p+1),\quad
W(S)=\sum_{p\in S}v_5(p+1).
\]

Because \(2^a+1\) is odd and \(5^e+1\equiv2\pmod4\), taking 2-adic valuations in (E) yields

\[
H(P)=a. \tag{2.1}
\]

Every \(p\in P\) is odd, so \(v_2(p+1)\ge1\). Consequently

\[
|P|\le a. \tag{2.2}
\]

This inequality is a lower bound on the possible size of \(a\) in terms of \(|P|\). It does not provide an upper bound on \(a\) when \(|P|\) is not independently bounded.

Let \(c=v_5(2^a+1)\). Taking 5-adic valuations gives

\[
c+W(P)=e. \tag{2.3}
\]

Equations (E), (2.1), and (2.3) are valid for every positive \(a,e\) satisfying the exact balance, independently of the extra H2 residue filters.

## 3. An explicit elementary bound with a fixed number of components

This section proves a conditional bound in full. It does **not** prove the needed uniform bound on the number of components.

### Lemma 3.1

Let \(k\ge2\), let \(2\le x_1\le\cdots\le x_k\) be integers, and suppose

\[
\prod_{j=1}^k\left(1+\frac1{x_j}\right)=2.
\]

Then

\[
\prod_{j=1}^kx_j\le(2k)^{2^k-1}
\le2^{k(2^k-1)}. \tag{3.1}
\]

**Proof.** Put

\[
B_i=\prod_{j=1}^ix_j,\qquad
f_i=\prod_{j=1}^i\left(1+\frac1{x_j}\right),
\qquad B_0=f_0=1.
\]

For \(0\le i<k\), all remaining factors exceed one, so \(f_i<2\). The quantity

\[
B_i(2-f_i)=2B_i-\prod_{j=1}^i(x_j+1)
\]

is a positive integer. Hence

\[
2-f_i\ge\frac1{B_i}. \tag{3.2}
\]

On the other hand, telescope the remaining increments:

\[
2-f_i
=\sum_{j=i+1}^k(f_j-f_{j-1})
=\sum_{j=i+1}^k\frac{f_{j-1}}{x_j}
<\frac{2(k-i)}{x_{i+1}}.
\]

Here \(f_{j-1}<2\) for every summand and \(x_j\ge x_{i+1}\). Combining with (3.2), and weakening the strict inequality if necessary, gives

\[
x_{i+1}\le2(k-i)B_i\le2kB_i,
\qquad B_{i+1}\le2kB_i^2.
\]

Starting with \(B_0=1\), induction proves

\[
B_i\le(2k)^{2^i-1}.
\]

At \(i=k\) this is the first inequality in (3.1). Finally \(2k\le2^k\) for every integer \(k\ge2\), proving the second. No primality, source graph, height estimate, or finite search is used. \(\square\)

### Corollary 3.2: an exact equivalent form of H2

H2 holds if and only if

\[
\exists K\in\mathbb N\quad\forall n\in\mathcal H,\qquad |P(n)|\le K. \tag{C}
\]

If (C) holds, an explicit valid choice is

\[
\boxed{A=(K+2)\bigl(2^{K+2}-1\bigr).} \tag{3.3}
\]

**Proof.** H2 implies (C) with \(K=A\) by (2.2).

Conversely, take the \(k=|P|+2\) prime-power components \(2^a,5^e\), and the individual primes in \(P\), and order them increasingly. Equation (E), divided by \(n\), is exactly the hypothesis of Lemma 3.1. Their product is \(n\), so

\[
2^a\le n\le2^{k(2^k-1)}.
\]

Thus \(a\le k(2^k-1)\). The integer function \(k\mapsto k(2^k-1)\) is increasing for \(k\ge1\); since \(k\le K+2\), (3.3) follows. Every predicate defining \(\mathcal H\) is retained unchanged. \(\square\)

Fixed-prime-count finiteness is classical; see Subbarao–Warren, Theorem 4. The elementary estimate above is included to make the missing quantifier completely explicit. There is no novelty or optimal-constant claim. In particular, proving only a bound depending on each individual \(n\) does not prove (C).

## 4. The two intrinsic forests and the fixed-e obstruction

For an ordinary prime \(q\notin\{2,5\}\), its valuation on the right of (E) is at most one. Thus every \(q\in P\) has exactly one occurrence on the left: in a source \(2^a+1\), in the other source \(5^e+1\), or in a single row \(p+1\). No ordinary prime outside \(P\) occurs on the left.

If \(q\mid p+1\) is ordinary, then

\[
q\le(p+1)/2<p.
\]

The unique-supply relation therefore defines two disjoint complete finite forests \(D_2,D_5\), with roots in the respective sources and union \(P\). They are intrinsic: once a source is fixed, its ordinary root factors and every subsequent row factorization are fixed.

Define

\[
X=c+W(D_2),\qquad Y=H(D_5),\qquad T=\frac{5^X}{2^Y}.
\]

Cancelling the ordinary nonroot factors in each complete forest gives

\[
(1+2^{-a})F(D_2)=T,\qquad
(1+5^{-e})F(D_5)=\frac2T. \tag{4.1}
\]

Both left sides exceed one. Hence

\[
1<T<2,\quad X\ge1,\quad
Y=\lfloor X\log_2 5\rfloor,\quad 2X\le Y\le a. \tag{4.2}
\]

The earlier charged-prefix proof gives, on the exact H2 class and in both e parities,

\[
e\le5^X\bigl(X+\lfloor\log_5(3X)\rfloor\bigr). \tag{4.3}
\]

Equation (4.3) is an inherited lemma, not newly reproved here. Its original source and later integration are identified in the references and source manifest.

Consequently, an unbounded-a family with bounded X has a subsequence with fixed e. At fixed e, \(D_5\), \(Y\), and

\[
X=e-W(D_5)
\]

are all fixed. In particular \(T\) is exactly fixed, and a retained prime cannot switch between the two source forests.

This exposes two remaining obligations in the transfer-based approach:

\[
\begin{aligned}
&\exists K\ \forall n\in\mathcal H,\quad X(n)\le K,\tag{U}\\
&\forall e_0\ \exists A_{e_0}\ \forall n\in\mathcal H,
\quad e(n)=e_0\Longrightarrow a(n)\le A_{e_0}.\tag{F}
\end{aligned}
\]

Together (U), (F), and (4.3) imply H2: only finitely many values of e remain, so take the maximum of their finitely many bounds. Conversely H2 implies both (U) by (4.2) and (F) directly. This is an equivalence relative to the proved prior lemma (4.3), not a proof of (U) or (F).

### 4.1 Why a fixed-phase comparison does not finish (F)

Take two exact balances with the same e, and write \(D=D_2\), \(D'=D_2'\). The intersection \(I=D\cap D'\) is downward closed. Let \(R_I\) be the product of its induced ordinary roots, and put

\[
d=Y+H(I),\qquad k_0=X-W(I),\qquad
\Delta=5^{k_0}R_I-2^d.
\]

For a downward-closed forest,

\[
F(I)=\frac{2^{H(I)}5^{W(I)}}{R_I}.
\]

As \(F(I)\le F(D)<T\), \(\Delta>0\). Also \(d\ge Y\ge2\), while \(5^{k_0}R_I\) is odd, so \(\Delta\) is odd. From (4.1),

\[
\begin{aligned}
J_a
&:=1+(2^a+1)\bigl(F(D\setminus I)-1\bigr)\\
&=(2^a+1)F(D\setminus I)-2^a\\
&=2^a\left(\frac{T}{F(I)}-1\right)
=2^{a-d}\Delta. \tag{4.4}
\end{aligned}
\]

Here \(d\le a\), since \(H(I)\le H(D)=a-Y\). The same calculation gives

\[
J_{a'}=2^{a'-d}\Delta.
\]

If \(a'\ge a\), therefore,

\[
2^{a'}+J_{a'}=2^{a'-a}(2^a+J_a),
\]

and hence

\[
\boxed{\gcd(2^a+J_a,2^{a'}+J_{a'})=2^a+J_a.} \tag{4.5}
\]

Thus the candidate linear polynomials \(x+J_a\) and \(2^{a'-a}x+J_{a'}\) are proportional. A moving-target gcd theorem requiring their coprimality cannot be invoked on them. Introducing two coordinates of the same base does not remove their actual multiplicative dependence. This is an exact hypothesis failure, not evidence that an infinite H2 family exists.

## 5. What the upstream forest reduction has actually proved

For \(p\in P\), let \(C(p)\) be the set of ordinary prime factors of \(p+1\), and let

\[
M(p)=2^{v_2(p+1)}5^{v_5(p+1)}.
\]

The leaf count is

\[
L(P)=|\{p\in P:C(p)=\varnothing\}|.
\]

The internal exception count is

\[
J(P)=|\{p\in P:C(p)\ne\varnothing,\ M(p)\ne2\}|.
\]

Leaves are excluded from \(J\); a branching vertex with \(M(p)=2\) is also excluded. These distinctions are part of the actual formal statement.

The upstream `ForestCore.bounded_complexity` theorem gives

\[
L(P)\le L_0,\quad J(P)\le J_0
\quad\Longrightarrow\quad
\max(a,e)\le A(L_0,J_0).
\]

The displayed witness in the source is

\[
N=2L_0+J_0,\quad C(h)=h2^h,\quad D(x)=x^x,
\]

\[
h_0=2,\qquad
h_{i+1}=64(L_0+1)D(C(h_i))^2,\qquad
A(L_0,J_0)=2C(h_N)^2+4.
\]

The source supplies a finite arithmetic proof of this implication. It counts critical vertices and uses the finite length obstruction for prime chains of the form \(p_{i+1}+1=2p_i\), reciprocal tails, and a rational prefix gap. The current audit reads the statement and proof structure; it is not a fresh execution of Lean or the official checker.

To complete the parent H2 through this route, one still must prove

\[
\exists L_0\ \forall n\in\mathcal H,\ L(P(n))\le L_0,
\]

and

\[
\forall L_0\ \exists J_0\ \forall n\in\mathcal H,
\quad L(P(n))\le L_0\Longrightarrow J(P(n))\le J_0.
\]

The first quantifier order cannot be replaced by a bound chosen separately for each n. A cutoff used to test a finite range of primes or exponents is not either of these uniform bounds.

## 6. Current mathematical conclusion

The normalization, count-cap equivalence, fixed-e identities, and conditional complexity implication are valid in the scopes stated above. They do not supply any of the missing universal bounds.

The newest signed-edit rectangle theorem is also a conditional comparison theorem. Its useful bounds depend on the number of genuinely changed prime labels, or on a separately imposed minimizing property. Arbitrary H2 candidates are not known to have bounded edit count or to be the smallest a in their e-fiber. The independent unbounded-case audit records the exact failure of replacing edit count by the intrinsic row budget.

In the signed binary case, a shared prime may cease to be a source root and remain as an internal vertex. Coprimality of two source factors alone does not exclude that. The independent bounded-case audit gives a complete prime-component example of this obstruction and explicitly does not claim a full E completion.

There is therefore no complete proof of the assigned H2 in this report, no verified value of its absolute A, and no H2 kernel-acceptance claim. The mathematical obstruction is a missing theorem applying uniformly to all actual admissible forests. It is not merely the absence of additional finite computation.

## 7. Sources and provenance

1. Exact target and the two child reductions, immutable upstream head:
   <https://github.com/lefttosolve2/open-math-agents/tree/b0e885d2487d6f824fbab8460b0bae887e1bb635/reductions>.
   Paths and independently recomputed blobs are in `sources.json`.
2. M. V. Subbarao and L. J. Warren, *Unitary Perfect Numbers*, Canadian Mathematical Bulletin 9 (1966), 147–153, DOI <https://doi.org/10.4153/CMB-1966-018-4>. Theorem 3 fixes the 2-adic exponent, and Theorem 4 fixes the total number of distinct primes. Neither theorem fixes only the exponent of 5.
3. S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322, primary scan <https://www.fq.math.ca/Scanned/27-4/graham.pdf>. The squarefree odd-part classification does not cover \(5^{e}\) with \(e\ge41\).
4. Earlier charged-prefix estimate: `Erdos1052/Research/2026-12-02/Recovered/charged_prefix/README.md`, blob `139bed4737fd5a7913f190cd3b77bc71144889f7`; the full original was read in previous research. The formula is retained here as an inherited result.
5. Fixed-e and one-sided integration, report commit `3c9178b1cbebfa557e17265c89e1b718721bf726`, README blob `1431eed6e6edab11b30a4a394854b715ac28d124`:
   <https://github.com/miracleyacchi-lab/open-math-research/blob/3c9178b1cbebfa557e17265c89e1b718721bf726/Erdos1052/Reports/one-sided-overlap-20261207/README.md>.
6. Signed-edit rectangle proof, commit `3cc20afb56c55159ee7ea4c4aa1cfabb1d804dab`, blob `f873b0b855dad11ba9142f9b9a2e4cf10f18975a`:
   <https://github.com/miracleyacchi-lab/open-math-research/blob/3cc20afb56c55159ee7ea4c4aa1cfabb1d804dab/Erdos1052/Reports/signed-edit-rectangle-20261207/PROOF.md>.
7. T. Maciejewski, *Bounded-box reductions in the Subbarao–Warren problem for unitary perfect numbers*, arXiv:2605.20475v2, <https://arxiv.org/abs/2605.20475>. The freshly read abstract explicitly does not claim finiteness. No bounded-box result is used as an unrestricted H2 bound.

The source audit is targeted. It does not claim an exhaustive new review of all publications or every archived lemma. The Hargrave Zenodo endpoints did not yield a fresh full text in this turn; the earlier archived scope audit is not presented as a new version check.
