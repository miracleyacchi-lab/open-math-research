# Bounded prefix defects force prime-forest termination

2026-12-07 JST. Working manuscript by /root/even_source.

## Outcome and scope

This continuation proves a general termination theorem for complete ordinary-prime forests whose **intermediate source defects** stay bounded. No bound on leaves, branching, width, depth, number of vertices, or unary heights is assumed. The main additional step is that the defect equations prevent updates to competing large roots. An infinite bounded-defect history would eventually update only one ray, where a finite predecessor graph forces a composite label.

This does **not** prove fixed-\(e\) finiteness or H2. A terminal exact forest has defect one, but that does not supply the intermediate bound used by the theorem. We also prove an ordering-independent obstruction: every pure leaf \(\ell\) forces an intermediate defect at least \((\ell-1)/2\). In the signed binary-exponent case, the exact source forces a large penultimate defect in every ordering.

The assigned target remains Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. The literal H2 includes even \(e\), requires \(e\ge41\), and requires \(8\nmid e\). All arguments below cover the broader positive exact equation. No finite exclusion catalogue is used.

## 1. Exact states and updates

Let \(a,e\ge1\), and let \(P\) consist of distinct primes outside \(\{2,5\}\), with

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

Ordinary valuations give complete rows

\[
p+1=2^{h(p)}5^{w(p)}\prod_{q\in C(p)}q,\qquad h(p)\ge1,\quad w(p)\ge0, \tag{1}
\]

with unique ordinary supply. Children are smaller than parents. Put

\[
H(S)=\sum_{p\in S}h(p),\quad W(S)=\sum_{p\in S}w(p),\quad
F(S)=\prod_{p\in S}(1+1/p).
\]

At fixed \(e\), the complete five-source forest \(D_5\) is fixed. Define

\[
Y=H(D_5),\quad X=e-W(D_5),\quad T=5^X/2^Y.
\]

Every actual binary forest \(D_2\) satisfies

\[
H(D_2)=a-Y,\quad W(D_2)+c=X,\quad c=v_5(2^a+1),\qquad
F(D_2)=\frac{T}{1+2^{-a}}. \tag{2}
\]

For the theorem, fix arbitrary integers \(X\ge0,Y\ge1,D\ge1\). Start from the empty forest. At a finite closed state \(S\), set

\[
k=Y+H(S),\quad K=X-W(S),\quad
R=\prod_{\text{roots of }S}p,\qquad
\delta=5^K R-2^k. \tag{3}
\]

The empty product is one. Retain only states with

\[
K\ge0,\qquad 1\le\delta\le D. \tag{4}
\]

Every retained defect is odd.

A bottom-up step adds a new ordinary prime whose complete children are a subset of the current roots. If their product is \(Q\), then

\[
p=2^h5^wQ-1,\qquad h\ge1,\quad 0\le w\le K. \tag{5}
\]

The choice \(Q=1\) creates a leaf. The label must be a new prime outside \(\{2,5\}\). The updated state is

\[
k'=k+h,\quad K'=K-w,\quad R'=(R/Q)p,
\]

\[
\boxed{\delta'=2^h\delta-5^{K-w}R/Q.} \tag{6}
\]

Both states must satisfy (4). These source-defect identities are inherited; the termination deduction below is the additional argument.

Every bottom-up ordering of an actual binary forest has positive intermediate defects, but they need not have a prescribed bound. Its terminal defect is one. Conversely, a finite complete ordinary-prime forest disjoint from the fixed \(D_5\), with \(W(S)\le X\) and \(\delta=1\), reconstructs (E): put \(a=Y+H(S)\), \(c=X-W(S)\); equation (3) gives \(2^a+1=5^cR\).

## 2. Termination theorem

**Theorem.** For fixed \(X,Y,D\), there are only finitely many admissible prefix histories satisfying (1), (3)–(6). In particular, there are only finitely many terminal forests admitting a bottom-up ordering with all intermediate defects at most \(D\).

An exact enumeration of the entire class terminates. Its maximum \(Y+H(S)\) is therefore a computable uniform bound depending on \(X,Y,D\). No advance cutoff on a prime, exponent, width, or path length is required.

If the initial defect \(5^X-2^Y\) is not in \([1,D]\), the class is empty. Otherwise the proof follows.

## 3. A pure leaf has an unavoidable defect cost

For a pure new leaf \(\ell=2^h-1\), \(h\ge2\), equation (6) becomes

\[
\boxed{\delta'=(2^h-1)\delta-2^k=\ell\delta-2^k.} \tag{7}
\]

Write \(k=uh+r\), \(0\le r<h\). Since \(2^k\equiv2^r\pmod\ell\),

\[
\delta'\equiv-2^r\pmod\ell.
\]

Here \(0<2^r<\ell\). Positivity therefore gives

\[
\boxed{\delta'\ge\ell-2^r\ge2^{h-1}-1
=\frac{\ell-1}{2}.} \tag{8}
\]

This holds independently of the leaf's position in the ordering. Its proof does not even require the leaf label to be prime.

Also,

\[
\delta=\frac{2^k+\delta'}{2^h-1}>2^{k-h},
\]

so

\[
\boxed{\delta\delta'>2^{k-h}(2^{h-1}-1)\ge2^{k-2}.} \tag{9}
\]

Thus bounded defects imply

\[
\ell\le2D+1,\qquad
h\le1+\lfloor\log_2(D+1)\rfloor.
\]

Distinct pure leaves have distinct heights. Their number is consequently at most

\[
M_D=\lfloor\log_2(D+1)\rfloor.
\]

Charged leaves each consume at least one unit of the total budget \(X\). Therefore every history has at most

\[
\boxed{L_0=X+M_D} \tag{10}
\]

leaves. This is a derived bound, not an assumed width condition. Inequality (9) also shows that a pure leaf can be inserted only while \(2^{k-2}<D^2\).

## 4. An infinite history would eventually be pure and unary

For a nonempty finite forest with \(L\) leaves and \(r\) roots, edge counting gives

\[
\sum_{\text{internal }p}(|C(p)|-1)=L-r.
\]

Hence its branching vertices number at most \(L-1\). Child sets never change during bottom-up construction. In particular, a leaf remains a leaf even when it subsequently acquires a parent.

The bound (10), applied to every finite prefix of a hypothetical infinite history, bounds the total number of leaf and branching events in that history. Charged events number at most \(X\), since each decreases \(K\).

After a finite stage, all added rows would therefore be pure unary:

\[
q\longmapsto q'=2^h q-1. \tag{11}
\]

The number of frontier roots would be fixed and finite. The value \(K\), and thus \(C=5^K\), would be fixed. Since \(k\) increases at each step, we may also assume

\[
2^k>2D. \tag{12}
\]

It remains to exclude an infinite history in this regime.

## 5. Cofactor comparison for an eligible update

Let \(q\ge3\) be the root updated in a pure unary step, and let \(B\) be the product of the other current roots. The exact state and update equations are

\[
CBq=2^k+\delta,\qquad CB=2^h\delta-\delta'. \tag{13}
\]

We claim

\[
\boxed{CB\le D^2(q+1)\le2D^2q.} \tag{14}
\]

First,

\[
2^h\delta=CB+\delta'
=\frac{2^k+\delta}{q}+\delta'
\le\frac{2^k+D}{3}+D<2^k
\]

by (12). Thus \(h<k\). Set \(s=k-h\ge1\) and define the integer

\[
z=\delta q-2^s.
\]

Multiplying the second equation in (13) by \(q\) and using the first gives

\[
2^h z=\delta'q+\delta>0,
\]

so \(z\ge1\). Eliminating once more gives

\[
\boxed{z\,CB=\delta^2+\delta'2^s.} \tag{15}
\]

Since \(2^s=\delta q-z\le\delta q-1\),

\[
CB\le\delta^2+\delta'2^s
\le D^2+D(Dq-1)\le D^2(q+1).
\]

This proves (14). Its content is that the other frontier roots cannot have a product arbitrarily larger than the updated root while the source defects stay bounded.

## 6. A sufficiently large update excludes all competing updates

Suppose an eligible root \(q>4D^3\) is updated. Equation (13) gives

\[
q'=2^h q-1=\frac{CB+\delta'}{\delta}q-1
>\frac{CBq}{D}-1.
\]

Hence

\[
Cq'>\frac{C^2Bq}{D}-C
>4D^2C^2B-C.
\]

Since \(C\le C^2B\) and \(D\ge1\), we obtain

\[
\boxed{Cq'>2D^2B.} \tag{16}
\]

For another root \(r\mid B\), the new cofactor is \(q'B/r\). Therefore

\[
C\frac{q'B}{r}>2D^2\frac{B^2}{r}\ge2D^2r,
\]

contradicting the necessary condition (14) for updating \(r\). Only the ray through \(q'\) can be updated. Further updates of that ray increase its root while leaving the other roots fixed, so (16) persists. Induction excludes every competing update thereafter.

An infinite history on finitely many frontier roots must eventually update an old root exceeding \(4D^3\). Otherwise all updated old roots would lie in a fixed finite set, but each update replaces its root by a strictly larger new prime, with no repeated labels. Thus an infinite history would eventually update only a single ray with a fixed cofactor \(B\).

This is the additional many-root reduction. The number of roots was not assumed bounded initially; the leaf estimate supplied that fact.

## 7. The remaining ray must produce a composite

Now \(C\) and \(B\) are fixed, and

\[
\delta'=2^h\delta-CB,\qquad
1\le\delta,\delta'\le D,\qquad \delta,\delta'\text{ odd}. \tag{17}
\]

Given \(\delta'\), the predecessor and height are unique:

\[
\boxed{
h=v_2(CB+\delta'),\qquad
\delta=\frac{CB+\delta'}{2^{v_2(CB+\delta')}}.
} \tag{18}
\]

Thus the finite directed graph on odd defects in \([1,D]\) has indegree at most one, including its edge label \(h\). An infinite walk in such a finite graph is eventually periodic: its recurrent component must be a directed cycle, and an exit followed by reentry would give a second predecessor. An infinite walk cannot stay forever among finitely many nonrecurrent vertices.

Consequently the multipliers \(2^h\) eventually repeat with a period \(t\). One complete period acts on the prime label by

\[
f(x)=Mx-A,\qquad M=2^{h_1+\cdots+h_t}>1,\quad A>0.
\]

Let \(p\) be the ordinary prime at a period boundary. Modulo \(p\), \(f\) is a permutation because \(M\) is a power of 2. The orbit of 0 returns to 0 after at most \(p\) iterations. The actual labels at period boundaries follow this same map, start at \(p\equiv0\pmod p\), and strictly increase. A later label is therefore divisible by \(p\) and greater than \(p\), contradicting primality.

This last one-ray modular-return mechanism is inherited. Sections 3–6 show why bounded defects force the general history into that regime, without an imposed width or unary-height cap.

## 8. Finite branching and a computable uniform bound

Excluding infinite histories is not yet enough without checking finite branching.

At a fixed state there are finitely many subsets of the current roots, hence finitely many \(Q\), and only \(K+1\) possible \(w\). From (6),

\[
2^h\delta=5^{K-w}R/Q+\delta'\le5^K R+D,
\]

so

\[
\boxed{2^h\le5^K R+D.} \tag{19}
\]

Thus only finitely many heights are possible. Each \(Q,w,h\) specifies one label through (5); primality, distinctness, and the defect condition are decidable by exact finite arithmetic. This candidate bound is derived from the state, not imposed as a search cutoff.

The tree of histories is finitely branching. If it were infinite, König's lemma would supply an infinite branch, already excluded. The entire tree is therefore finite.

Breadth-first enumeration of precisely these allowed choices terminates. Its maximum \(Y+H(S)\) is a computable uniform bound for this class, and bounds \(a\) for actual fixed-\(e\) endpoints. This proves the theorem.

Unlike an exclusion of infinite nested chains of full solutions, this argument excludes infinite branches of **all bounded-defect prefixes**. It therefore handles the terminal-antichain issue within the stated class.

## 9. The missing scheduling assertion

To obtain general fixed-\(e\) finiteness from this theorem, one would need to prove, for example:

> There exists \(D(X)\) such that every actual terminal binary forest at transfer \(X\) admits a bottom-up ordering whose intermediate defects are all at most \(D(X)\).

No proof of this assertion was obtained.

### 9.1 Large pure leaves cannot be hidden by reordering

Equation (8) applies in every ordering. A forest containing a pure leaf \(\ell\) has peak defect at least

\[
\boxed{(\ell-1)/2.} \tag{20}
\]

Thus a scheduling bound would already bound every pure Mersenne leaf by \(2D(X)+1\). Reordering itself cannot establish that arithmetic bound.

The older relaxed integer-labelled padding construction has fixed \(e=44\), \(X=29\), and exponents \(n=232\cdot3^j\). A tripling extension appends a pure leaf \(2^{n+1}-1\). Equation (20) forces peak defect at least \(2^n-1\) in every ordering of those relaxed forests.

Those labels fail genuine primality and ordinary-prime coprimality, and the binary valuation lies outside H2. This is **not** an H2 counterexample. It only shows that exact source equations and integer-labelled successor bookkeeping alone cannot prove a bounded scheduling assertion. No new numerical examples of that construction were generated.

### 9.2 Signed source exponents force a large penultimate defect

For every actual endpoint with \(a=2s\), \(s\ge3\) odd, put

\[
A_\pm=2^s\pm2^{(s+1)/2}+1.
\]

Then \(A_-A_+=2^a+1\), and the two factors are coprime because their difference is a power of 2. Every ordinary source root \(p\) divides one factor, hence \(p\le A_+\).

Also \(2^a\equiv-1\pmod p\) forces \(v_2(\operatorname{ord}_p(2))=2\). Therefore \(p\equiv1\pmod4\) and \(h(p)=1\).

The last vertex in any bottom-up ordering is a source root. Let \(B=R/p\) be the product of the other full roots and \(c=v_5(2^a+1)\). Reversing this last addition to the terminal defect one gives

\[
\delta_{\rm penultimate}
=\frac{1+5^cB}{2}
=\frac{1+(2^a+1)/p}{2}.
\]

Thus every ordering satisfies

\[
\boxed{
\delta_{\rm penultimate}\ge\frac{1+A_-}{2}
=2^{s-1}-2^{(s-1)/2}+1.
} \tag{21}
\]

This uses actual source primes and neither assumes nor excludes odd \(e\). It integrates the inherited signed factorization with the reverse-defect formula; the parent independently derived it during this continuation.

Equation (21) does not disprove \(D(X)\), because a divergent actual fixed-\(X\) signed family has not been constructed. It shows that proving the scheduling bound would already exclude that escape mechanism. Such a bound cannot simply be inferred from terminal defect one.

## 10. Remaining gap and prior-work scope

The termination theorem bounds all forests with a bounded-defect ordering. We have not proved that all actual terminal forests admit such an ordering with a bound depending only on \(e\) or \(X\). In fact (20) and (21) show two quantities that any such bound would already control.

The earlier wording “a fixed charge budget does not bound pure complexity” should be read as **no such general bound has been derived**. No counterexample among actual exact solutions proves a charge-dependent bound impossible.

The source-defect equations and the final one-ray periodic/composite obstruction are inherited. The additional argument developed here is the leaf defect cost, the cofactor comparison, the exclusion of competing updates, and the resulting finite-branching termination theorem. The cached ledger was searched for bounded-defect, peak-defect, and cofactor-dominance results, and the prime-reuse and recurrent-path entries were read. No identical general termination statement was located in that targeted comparison; this is not a worldwide-priority claim.

No general bound on \(a,e,X\), and no completed proof of H2, is claimed.

## 11. Checks and sources

The companion arithmetic checks test the identities, constants, and known exact solutions. They are not finite searches over potential H2 exponents and do not prove the infinite-history theorem. All genuine solution controls have \(e=1\) or \(e=4\), outside H2. No new Lean kernel run or remote mutation is claimed.

- Exact target: [TARGET_H2.txt](TARGET_H2.txt), blob b9ea54b770ec502f2dc5884bfa3e4178546b9985.
- Common-core defect: [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/e3b246a146a636c761b9871c8e15ffaa22dd4554/Erdos1052/Reports/common-core-defect-20261206/PROOF.md), blob 6183af817abe906866896fb9758e2a2c5e240e5d.
- Prime-reuse obstruction: [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/30f7c4568d80871e33755446b236ed815f2d7368/Erdos1052/Reports/prime-reuse-ray-20261206/PROOF.md), blob 282432a4082dcc0fdeccf5737f66f5b0470d9c18. Its one-ray theorem and effective one-ray gaps are inherited.
- Recurrent ancestor paths: [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/bc7e74ff7b6c128da3499283c431d62da7f3d8cf/Erdos1052/Reports/recurrent-path-obstruction-20261204/PROOF.md), blob 81a3c2bcfa478e3d783c3737b76f1cbcc2902994.
- Relaxed integer padding: [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/79d2c132bcb8d13f7adf653a89ad3ff894b36694/Erdos1052/Reports/exact-integer-padding-20261205/PROOF.md), blob 387397e27a419134fb8fd9772b06551f395bc012. The cited fixed-\(e\) family is not a genuine-prime forest or an H2 family.
- Previous general attempt: [general_fixed_e_attempt.md](https://github.com/miracleyacchi-lab/open-math-research/blob/182a1e1ced12855f5104ab3a3effd39fa8715326/Erdos1052/Reports/h2-general-proof-audit-20261207/FIXED_E.md). The present theorem addresses all prefix branches under a defect bound; it does not use compactness alone as a contradiction.

A targeted literature check also read Hančl–Kolouch, “Erdős' method for determining the irrationality of products,” *Bulletin of the Australian Mathematical Society* 84 (2011), 414–424, DOI [10.1017/S0004972711002309](https://doi.org/10.1017/S0004972711002309), Theorems 1.1 and 2.1 in the primary publisher PDF. Their product criterion requires sufficiently rapid, essentially doubly exponential denominator growth. Such growth has not been derived for arbitrary forests here, so the result is not used as an input.

