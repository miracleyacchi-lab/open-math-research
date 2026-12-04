# Exact contraction of anchor paths and sparse repeated supports

Write the odd support of a unitary perfect number as its disjoint dyadic paths. The path rooted at anchor $b$ has exponent $e_b$ at its root, length $L_b$ in edges, and final label $u_b=1+2^{L_b}(b-1)$. All noninitial labels have exponent one. Put $h_b=v_2(b^{e_b}+1)$ and let $\operatorname{odd}(n)$ denote the odd part. The two exact equations on this contracted data are
\[
 a+1=\sum_b(h_b+L_b),\qquad
 \prod_b b^{e_b-1}u_b=(2^a+1)\prod_b\operatorname{odd}(b^{e_b}+1).
\]
Indeed each noninitial block contributes $p+1=2q$ for its predecessor $q$. Cancel every supplied predecessor against one copy in $N$. These equations are also sufficient for disjoint prime paths with the stated exponents and positive $a$, by reversing the same cancellation. In particular, whenever $b$ has a regular successor, the binary and anchor sources together must furnish exactly $e_b-1$ further copies of $b$; when $L_b=0$ they must furnish $e_b$. Every nonroot tip is supplied once by these sources, and every other nonroot label is supplied zero times by them. The odd identity refines the earlier count restricted to singleton tips. [Earlier tip count](../supply-and-anchors-20261204/ORDERED_TIPS.md)

## Distribution by number of repeated odd bases

Let $\mathcal R$ be the repeated odd primes and $\rho=|\mathcal R|$. On the singleton primes select one singleton child dividing $p+1$, when one exists. The increasing chains so obtained are disjoint by the exact unit incoming multiplicities. Their first labels are among the primes $q=2^h d-1$ with $h\ge1$ and $d$ supported on $\mathcal R$. This selection need not agree with the dyadic path partition: a general link here has $v'+1=m v$ with even $m\ge2$.

For fixed $\rho$, at most $O_\rho((\log(3Y))^{\rho+1})$ possible first labels are at most $2Y$. Each increasing chain visits $[Y,2Y]$ at most twice because successive labels satisfy $v'-1\ge2(v-1)$. Thus uniformly, even with varying bases and unbounded primary exponents,
\[
 \#\{Y\le p\le2Y:v_p(N)=1\}\ll_\rho(\log(3Y))^{\rho+1},\qquad
 \sum_{\substack{p>Y\\v_p(N)=1}}\frac1p
       \ll_\rho\frac{(\log(3Y))^{\rho+1}}Y .
\]
More generally if for some $0<\alpha<1$ the sums $\sum_{r\in\mathcal R}r^{-\alpha}$ are uniformly bounded, the number of possible starting labels at most $2Y$ is $O(Y^\alpha)$ by the convergent, uniformly bounded Euler product $\prod_{r\in\mathcal R\cup\{2\}}(1-r^{-\alpha})^{-1}$. The reciprocal tail is then $O(Y^{\alpha-1})$. Repeated blocks themselves contribute at most $\sum_{n>Y}n^{-2}$ beyond a base cutoff $Y$, regardless of rank.

For an infinite family with bounded $\rho$, take a diagonal limit of odd prime exponents in $\{0,1,\ldots,\infty\}$; exponents $\infty$ contribute one to the abundancy product. The binary exponent can be taken to tend to infinity since there are only finitely many solutions with bounded binary exponent. The uniform singleton and repeated estimates give an exact limiting odd product of two. It cannot have finite positive support, as the numerator of a product of two or more odd primary factors $1+1/n$ is divisible by four whereas twice its odd denominator is not. One or zero such factors give a product below two. Thus infinitely many singleton primes must stabilize along that subsequence. The [absolute localization](SQUAREFREE_GAP.md) forces a fixed repeated odd base as well. In contrast with a fixed-rank compactness argument, no bound on the total number of different prime bases of the solutions is used. [Fixed binary-component finiteness](https://doi.org/10.4153/CMB-1966-018-4)

## A bound relating the binary exponent and the greatest odd prime

Write $P$ for the greatest odd prime factor. Along an increasing chain starting at $w$ with links $v_i+1=m_i v_{i-1}$ write $M_j=\prod_{i\le j}m_i$; then $v_j/M_j=w-\sum_{i\le j}1/M_i\ge w-1$. As all chain labels are odd, the power of two supplied by all the labels on this chain is at most
\[
      (w+1)M_L\le P(w+1)/(w-1)\le2P.
\]
A repeated block also costs at most $\log_2(P+1)$ dyadic units: an even exponent costs one, and an odd exponent costs $v_2(r+1)$. If $D=\sum_{r\in\mathcal R}(v_r(N)-1)$, every non-Mersenne starting label uses at least one copy of a repeated prime, so there are at most $D+\rho$. The Mersenne starting labels have distinct prime exponents at most $\log_2(P+1)$. Consequently
\[
       a+1\le
       \bigl(D+2\rho+\pi(\log_2(P+1))\bigr)\log_2(2P).
\]
In particular, for bounded total excess $D$ one has $\log P\gg_D\sqrt{a\log(2a)}$ as $a\to\infty$.

## Remaining alternatives at bounded total excess

If $D$ stays bounded, only finitely many singleton chains can start at non-Mersenne leaves, uniformly in the family. If the limiting stable singleton support also contains only finitely many Mersenne leaves, one can choose stabilized child assignments by diagonal extraction. Every stable singleton either descends to a smaller stable singleton through that choice or is a terminal. Such a terminal has no actual singleton child for all sufficiently late members unless it has a fixed singleton child; its finitely many odd factors can be checked one at a time. All stable singletons are then covered by finitely many disjoint ascending paths. At most $D+\rho$ stable non-Mersenne starts occur, by applying the same inequality to any finite set of them.

A single infinite path among these finitely many paths would have irrational product by the [prime-ray irrationality argument](../../Research/2026-12-01/resume/task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md). All other factors are rational, including the finitely many stabilized repeated blocks. Hence the limiting support must have infinitely many different Mersenne starting labels or at least two disjoint infinite ascending paths. In the second alternative with finitely many starting labels the paths eventually have power-of-two multipliers. Indeed extra odd cofactor occurrences at chosen edges can come from repeated primes only finitely often by the total capacity bound. A nonchosen singleton cofactor is never used by a second vertex and is the top of its own selected path. There are only finitely many such finite-path tops. The simultaneous product of several infinite paths remains the obstruction to applying the single-path irrationality theorem.
