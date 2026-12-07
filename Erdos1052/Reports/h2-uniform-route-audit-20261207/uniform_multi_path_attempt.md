# Fixed numbers of arbitrary prime paths can approach abundance 2

2026-12-07 JST. Mathematical derivation using a cited unconditional prime-distribution theorem. Original Erdős1052 H2 is not proved here.

## 1. Result and its exact scope

There exist a fixed finite set A of distinct primes outside {2,5}, and 220 fixed, pairwise disjoint, infinite ascending prime paths

\[
p_{j,0}<p_{j,1}<\cdots,\qquad
p_{j,k+1}=m_{j,k+1}p_{j,k}-1,
\quad m_{j,k+1}\in\mathbb N,\quad 6\mid m_{j,k+1},
\]

whose labels avoid A and {2,5}, such that

\[
\boxed{F(A)\prod_{j=1}^{220}\prod_{k\ge0}(1+1/p_{j,k})=2.}
\tag{1}
\]

The finite partial products are strictly below 2 and tend to 2. In particular, the one-path uniform rational-gap theorem in the earlier report does **not** extend to an arbitrary fixed finite number of paths if arbitrary integer multipliers are allowed. This is false even with genuine prime labels, no repeated labels, a fixed finite prefix, fixed initial primes on every path, and the precise rational target 2.

This construction is deliberately outside the complete-forest domain of H2. Every added path vertex is 2 modulo 3, so its successor is divisible by 3. Two such rows already violate the unique ordinary supply of 3 in the exact equation (E). In particular, the multipliers here are not {2,5}-smooth. Neither a genuine complete prime forest nor any exact H2 endpoint is constructed. The result rules out a proposed proof relaxation; it does not disprove either submitted H2 child.

No numerical prime search or unproved prime-producing conjecture is used for the infinite construction. The numerical value 220 is a convenient sufficient constant, not an optimum.

## 2. External input and a useful consequence

The input is Haynes–White, *Group automorphisms with prescribed growth of periodic points, and small primes in arithmetic progressions in intervals*, Theorem 1.6. For each fixed kappa>20.1, there exist epsilon>=0 and a modulus threshold N0 such that every reduced residue class modulo n>=N0 contains a prime in

\[
[y,y+y/n^{1+\epsilon})\qquad(y>n^\kappa).
\tag{2}
\]

The theorem is unconditional; the proof treats both possible exceptional real zeros and their absence. We use kappa=21 and only epsilon>=0. The exact threshold need not be explicitly computed for the existence result below.

**Lemma.** For all sufficiently large real x, and every positive integer q with

\[
q\le\tfrac12x^{1/22},
\tag{3}
\]

there is a prime p satisfying

\[
\boxed{x<p<x+4x^{21/22},\qquad p\equiv-1\pmod q.}
\tag{4}
\]

**Proof.** Set u=x^(1/22) and

\[
n=q\lfloor u/q\rfloor.
\]

By (3), u/2<=n<=u. Choose x large enough that u/2>=N0 and x>=2. Then n>=N0, q divides n, and y=x+1>n^21. Apply (2) to the residue n-1 modulo n and to y. It gives p>=x+1>x and

\[
p-x<1+\frac{x+1}{n^{1+\epsilon}}
\le1+\frac{2(x+1)}{x^{1/22}}
\le4x^{21/22}.
\]

For the last comparison, x^(1/22)+2<=2x for x>=2. The residue condition modulo n implies the desired one modulo q. This proves the lemma. The use of y=x+1 avoids any issue with the closed left endpoint in (2).

This modulus-enlargement argument is useful because (2) as written has a relative interval length depending on n, whereas (4) gives a power saving relative to x while retaining the required congruence modulo the original q.

## 3. The exact deficit update

For any finite distinct-prime set with abundance 1<F<2, define

\[
x=\frac{F}{2-F}>0.
\]

If a new prime p>x is adjoined, then F'=F(1+1/p) remains below 2. Direct calculation gives

\[
\boxed{x'=\frac{F'}{2-F'}=\frac{x(p+1)}{p-x}.}
\tag{5}
\]

Also F=2x/(x+1), so x tending to infinity is exactly the assertion F tending to 2 from below.

If p satisfies (4), then

\[
x'>\tfrac14x^{23/22}.
\]

Set

\[
\alpha=\frac{45}{44}>1.
\]

Whenever x>=4^44,

\[
\boxed{x'>x^\alpha\ge4x,\qquad p<2x.}
\tag{6}
\]

Indeed, x^(1/44)>=4, and 23/22-alpha=1/44. The inequality p<2x follows from 4x^(21/22)<=x, which already holds for x>=4^22. Thus each such update makes the next x exceed every prime used so far, provided this was true before the update.

## 4. A finite initial prefix reaches the needed threshold

Start from

\[
A_* = \{3,7,11,13,17\}.
\]

Exact arithmetic gives

\[
F(A_*)=\frac{4608}{2431}<2,
\qquad x_* =\frac{2304}{127}>17.
\tag{7}
\]

While x is below the required fixed threshold, choose a prime p in (x,2x). This follows from Bertrand's postulate applied to floor(x): an integer prime strictly above floor(x) is strictly above x, and the upper bound 2 floor(x)<=2x is sufficient. Since x exceeds every old prime, p is fresh and is outside {2,5}.

Formula (5), whose right-hand side decreases as p increases, gives

\[
x'>2x+1>p.
\tag{8}
\]

Consequently this finite-prefix construction preserves F<2, distinctness, and x>max A, and reaches every prescribed fixed threshold after finitely many steps.

Freeze the resulting set as A once

\[
x_0\ge Z:=\max\{4^{44},(2N_0)^{22}\}.
\tag{9}
\]

Increasing Z if necessary has no effect on the argument. The prefix A is now fixed forever. It contains the seed (7); it does not depend on how far the later paths are extended.

## 5. Initialize 220 paths, then extend them cyclically

Let L=220. By the binomial theorem,

\[
(1+1/44)^{44}>2,
\qquad \boxed{\alpha^L>2^5=32.}
\tag{10}
\]

Index all subsequent additions by n=0,1,2,... . Before addition n, let F_n be the abundance of A and all previously added primes, and let x_n=F_n/(2-F_n).

For the first L additions, apply the lemma with q=3. Condition (3) holds because x_n>=Z>=4^44 and hence x_n^(1/22)/2>=8>3. Let the resulting primes be p_0,...,p_(L-1). They are the starts of the L paths.

For n>=L, set

\[
q_n=3p_{n-L},
\tag{11}
\]

and use the lemma to choose p_n congruent to -1 modulo q_n. We must prove its size condition (3), rather than assume it.

Write t=x_(n-L). By (6), every intervening step raises x at least to the power alpha, so

\[
x_n>t^{\alpha^L}>t^{32}.
\]

On the earlier step p_(n-L)<2t. Since t>=4^44,

\[
\frac{x_n^{1/22}}2
>\frac12t^{16/11}
>6t
>3p_{n-L}=q_n.
\tag{12}
\]

The middle comparison is equivalent to t^(5/11)>12 and follows already from t>=4^44. Thus the lemma applies on every cyclic extension. This completes the induction: no stage is left to an unproved prime-existence claim.

By (6), each new prime exceeds every earlier one. For each j=0,...,L-1, define path j to consist of

\[
p_j,p_{j+L},p_{j+2L},\ldots.
\]

The paths are disjoint and ascending. Equation (11) implies

\[
p_n+1=m_n p_{n-L},\qquad 3\mid m_n.
\]

All these primes are odd, so m_n is also even. Hence 6 divides every path multiplier m_n. Every path has infinitely many vertices.

Finally, x_(n+1)>x_n^alpha implies x_n tends to infinity, while all F_n<2. Thus F_n=2x_n/(x_n+1) tends to 2. Grouping this positive convergent product into the fixed finite number L of paths gives (1).

## 6. Why this is a relevant obstruction, and why it is not H2

The earlier one-path theorem allows arbitrary integer multipliers m>=2, including multipliers that would represent sibling factors in a selected path of a complete forest. Its finite-prefix corollary separates every such one-path product from the rational target 2 by a positive gap depending on the fixed prefix cutoff.

For the fixed A and the fixed starts just constructed, the analogous assertion with 220 paths is false: no positive gap can separate all finite prefixes from 2. Counting each element of A as a singleton path also yields a counterexample with a fixed finite total path count. In particular, irrationality of each individual path limit is insufficient to prove irrationality of their product.

The distinction from a genuine complete forest is explicit. The chosen primes satisfy p_n=2 mod3; therefore 3 divides p_n+1 for every n. In (E), the ordinary prime 3 has available exponent one on the right, whereas two such rows alone already contribute exponent at least two on the left. Also every m_n is divisible by 3, so it is not of the form 2^h5^w. Adding missing factors cannot repair this ordinary-prime multiplicity collision.

For a genuine complete forest with at most L0 leaves, the identity

\[
\sum_{v\text{ internal}}(\#C(v)-1)=L-r
\]

bounds the total branching excess by L0-1. A leaf-path partition can encounter an ordinary factor in its multiplier only at a branching vertex. Beyond finitely many such events, the path multipliers are exactly 2^h5^w. The construction above has an ordinary multiplier factor on every extension and is therefore excluded. A proof of the bounded-leaf H2 child must exploit this smoothness and/or the full source equations; it cannot use only the unrestricted multiple-path relaxation.

## 7. The smooth multiple-ray problem left open

For r rays with current roots p_i, cumulative multipliers M_i and fixed initial numerator C, the exact residual against U/V is

\[
z=U\prod_{i=1}^r p_i-VC\prod_{i=1}^r M_i.
\]

Updating ray i gives

\[
\boxed{z'=m_i z-U\prod_{j\ne i}p_j.}
\tag{13}
\]

For one ray the subtraction term is constant and the inherited bounded-state argument applies. For multiple rays it is a moving cofactor. Rational limit control bounds this residual by a sum of cofactors, not by an absolute integer constant. No justified reduction to the old finite-state proof was obtained.

At fixed total five-charge, eventual pure dyadic unary rays have normalized limits

\[
\theta_i=p_{i,0}-\sum_{j\ge1}2^{-H_{i,j}},
\]

and rational total abundance constrains the product of these theta_i. It does not make each theta_i rational. This observation does not assert a smooth-prime counterexample. A uniform gap for the genuine smooth multiple-ray class remains unresolved in this investigation.

## 8. Sources, checks and provenance

- Alan Haynes and Christopher J. White, *Group automorphisms with prescribed growth of periodic points, and small primes in arithmetic progressions in intervals*, Advances in Mathematics 252 (2014), 572–585, DOI [10.1016/j.aim.2013.11.014](https://doi.org/10.1016/j.aim.2013.11.014); Theorem 1.6 and Section 3. [Primary preprint](https://arxiv.org/abs/1309.2562), [full primary manuscript mirror](https://citeseerx.ist.psu.edu/document?doi=0234b3dfbae9a02fcb28b14e2692a925a68a8862&repid=rep1&type=pdf). The author manuscript's exact theorem statement and exceptional/nonexceptional proof were read; the [publisher record](https://www.sciencedirect.com/science/article/pii/S0001870813004374) confirms the final title, authors, volume, pages and publication date. This report derives the modulus-enlargement lemma and the prime-path construction from that theorem.
- Darrel Edwin Welch, *Some Problems Involving Prime Numbers*, Cardiff University PhD thesis (2007), Theorems 6.0.2 and 6.3.1 and Chapter 6. [Repository record](https://orca.cardiff.ac.uk/id/eprint/56147/), [primary thesis](https://orca.cardiff.ac.uk/id/eprint/56147/3/U584908%20DEC%20PAGE%20REMOVED.pdf). This was the initial discovery route: its q^328 and x^(655/656) theorem also gives the construction with 6000 cyclic paths. The final proof above uses Haynes–White instead.
- Earlier one-path gap: [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/45b6386f5f918304fb1be094d5bc46b4e70890ed/Erdos1052/Reports/two-path-witness-20261205/PROOF.md), blob fc319982266a23fc49a34201018c1bc1c04f5985, read in full.
- Bounded-defect history theorem and diagonal rate analysis: current local deep_fixed_e_attempt.md and deep_diagonal_gap.md, previously published in report commit 8020a4a331d437d8a1ad2f68077a3a2d253124c5. Neither supplied a multiple-ray smooth gap.

The companion exact-arithmetic script checks (5), the seed, the rational-exponent certificates via integer powers, and finite examples of the enlarged-modulus inequalities and moving-cofactor identity. The executed result records 3724 deficit updates, 2450 enlarged-modulus controls, 189 residual controls and two small Bertrand-prefix steps. Such checks do not replace the cited prime-distribution theorem or the all-size induction. No claim is made that the enormous construction was numerically generated, that the cited ineffective thresholds were evaluated, that any H2 cases were excluded, or that a Lean kernel accepted this proof. No worldwide-priority claim is made.
