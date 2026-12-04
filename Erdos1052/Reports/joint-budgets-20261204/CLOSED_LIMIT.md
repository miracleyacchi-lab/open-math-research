# An odd-support-closed sequence with exact dyadic balance and abundancy tending to two from below

For each sufficiently large integer $B$, take all odd primes $p\le B$, and put
$$
 X=2B-1,\qquad t_p=\max\{t\ge1:p^t\le X\},\qquad
 a=\sum_{3\le p\le B}v_2(p^{t_p}+1)-1,\qquad
 N_B=2^a\prod_{3\le p\le B}p^{t_p}.
$$
All prime-indexed products and sums here range only over primes. Let $F_B=\prod_{3\le p\le B}(1+p^{-t_p})$. Then, as $B\to\infty$,
$$
 \frac{\sigma^*(N_B)}{N_B}=(1+2^{-a})F_B
 =2-\frac{2\log 2}{\log B}+O\!\left(\frac1{(\log B)^2}\right).
$$
In particular these are strictly deficient for all sufficiently large $B$. The number of anchors tends to infinity. The following two necessary constraints hold exactly for every member.

* The total 2-adic supply equals $a+1$ by definition. The binary block supplies no powers of 2.
* Every odd prime divisor of every odd source $p^{t_p}+1$ is at most $(p^{t_p}+1)/2\le B$, so it already occurs in the chosen support. This verifies odd-source closure even at repeated odd blocks.

The fixed cutoff $2B-1$ uses the evenness of every odd source to move the square-root transition just far enough to control the sign of the gap.

## Proof of the asymptotic

For $p\le X^{1/3}$ maximality gives $p^{t_p}>X/p\ge X^{2/3}$, and hence the sum of $p^{-t_p}$ over these primes is $O(X^{-1/3})$. For $X^{1/3}<p\le\sqrt X$ the exponent is exactly 2, so the sum over this range is at most $\sum_{n>X^{1/3}}n^{-2}=O(X^{-1/3})$. For $\sqrt X<p\le B$, the exponent is 1. Consequently
$$
 \log F_B=\sum_{\sqrt X<p\le B}\frac1p+O(X^{-1/3}),
$$
since the errors $O(p^{-2})$ in the last logarithms total $O(X^{-1/2})$. The quantitative prime number theorem implies
$$
 \sum_{p\le y}\frac1p=\log\log y+C+O((\log y)^{-2}).
$$
For instance substitute $\pi(y)=\operatorname{Li}(y)+O(y/(\log y)^3)$ into $\pi(y)/y+\int_2^y \pi(t)t^{-2}dt$; the integrated main term equals $\log\log y$ plus a constant and the error tail is $O((\log y)^{-2})$. Thus
$$
 F_B=\frac{2\log B}{\log(2B-1)}
        \left(1+O((\log B)^{-2})\right).
$$
The asserted expansion follows and $a\ge\pi(B)-2$, making the binary correction negligible. Every odd prime $p\le\sqrt X$ has $t_p\ge2$ and is an anchor. [Quantitative prime number theorem, Theorem 24](https://www.math.uni-bonn.de/people/assing/lectures/analytic_nt.pdf)

## What the construction controls

For $p\in(\sqrt X,B]$ in the class $2\pmod3$, the source $p+1$ supplies at least one factor 3. By the prime number theorem in the fixed progression $2\pmod3$, these sources alone supply $(1/2+o(1))B/\log B$ copies. The required exponent at 3 is $t_3=\lfloor\log X/\log3\rfloor$. Thus the odd multiplicity budget fails decisively. The divisors of $2^a+1$ have no size constraint in this family. No unitary perfect numbers are produced. [Prime number theorem in arithmetic progressions, Section 9](https://math.colorado.edu/~rohi1040/expository/analytic.pdf#page=33)

One can instead give the same odd product a binary exponent $a'=\lfloor\log_2(2B-1)\rfloor-1$. Then $2^{a'}+1\le B$, giving prime-support closure at the binary source too. The correction $2^{-a'}=O(B^{-1})$ leaves the asymptotic unchanged, but $a'+1=O(\log B)$ is much smaller than the odd sources' required dyadic sum. These two choices distinguish full support closure from simultaneous dyadic balance and full support closure.

## An $O((m\log m)^{-1/2})$ gap at every sufficiently large prescribed anchor count

The cutoff can be tuned to achieve a much smaller positive deficiency at *each* sufficiently large rank $m$. All odd-source prime support and the exact dyadic budget still hold. This is a witness upper bound on the smallest positive deficiency in this model.

For integers $B,X$ put $t_p=\max(1,\lfloor\log_p X\rfloor)$ for every odd prime $p\le B$, and write $F(B,X)$ for the odd abundancy. Throughout $X\le2B-1$, every odd prime in $p^{t_p}+1$ is at most $B$: singleton blocks satisfy $p+1\le B+1$, and the higher powers satisfy $p^{t_p}\le X$. At $X=\lfloor B/2\rfloor$ the same expansion proved above gives
$$ F(B,X)=2+\frac{2\log 2}{\log B}+O((\log B)^{-2}). $$
The factors with $p>X$ remain singleton under the maximum with 1; the whole interval $\sqrt X<p\le B$ contributes the same prime harmonic sum as before. At $X=2B-1$ the expansion has the negative sign.

Set $T_B=2-10/\sqrt B$. For all sufficiently large $B$, the two endpoint products straddle $T_B$. Let $x_B$ be the smallest integer $X\ge1$ with $F(B,X)\le T_B$, so $B/2<x_B\le2B-1$ by monotonicity in $X$. Starting from any sufficiently large $B_0$, put $X_B=\max_{B_0\le b\le B}x_b$. Then $X_B\le2B-1$, $X_B>B/2$ and $F(B,X_B)\le T_B$.

Choose a record index $b\le B$ with $x_b=X_B$. Since $2b>X_B>B/2$, we have $b>B/4$. At this record the final cutoff increment reaching $T_b$ occurs at a single integer $p^k=x_b$, $k\ge2$. Its odd abundance changes by a relative factor $1+O(1/p^{k-1})=1+O(b^{-1/2})$, because $p^{k-1}\ge\sqrt{x_b}>\sqrt{b/2}$. Thus $2-F(b,X_B)=O(b^{-1/2})$. At this fixed $X_B$ introducing any extra primes can only increase $F$. Consequently
$$
 \frac{10}{\sqrt B}\le 2-F(B,X_B)=O(B^{-1/2}).
$$

The anchor count is nondecreasing with $B$ and $X_B$. At each transition from $B-1$ to $B$ the only possible new anchor types are a new prime $B$ and a previously singleton base whose square crosses the cutoff. At the old cutoff the extra prime, if any, is a singleton, and the product is at most
$$ T_{B-1}(1+1/B)<T_B+2/B. $$
If $X_B$ increases, it stops at the first cutoff reaching $T_B$ by the definition of $x_B$. At a square $q^2$ the relative drop equals $(q-1)/(q(q+1))\ge1/(2q)\ge1/(2\sqrt{2B})$. Before reaching the target the product exceeds one. Thus the first such square already removes more than $2/B$ for sufficiently large $B$. There can be at most one crossed square in this transition. The rank increments by at most two.

If a jump of two skips a desired rank, keep the new prime but restore the unique formerly singleton regular prime $q$ to exponent one. The adjustment removes precisely one anchor. Here $q^2=X_B>B/2$, and it was the first crossed square; the preceding cutoff is below $q^2$, so this adjustment undoes its promotion from exponent one to two. The relative increase in $F$ is at most $1+1/q$, and the absolute increase is at most $2\sqrt{2/B}$. This is smaller than the reserved margin $10/\sqrt B$. The adjusted block $q+1$ still has all its odd prime factors in the same support.

For every configuration use the exact dyadic exponent $a=\sum_p v_2(p^{t_p}+1)-1$. The binary correction is $O(2^{-\pi(B)})$, preserving strict deficiency and the bound. Every odd prime $3\bmod4$ is an anchor regardless of exponent, since $(p+1)/2$ is even. The prime number theorem in this fixed progression gives $m\asymp B/\log B$ both before and after the possible adjustment. It follows that for **every sufficiently large integer $m$** there exists such a configuration with exactly $m$ anchors and
$$
 0<2-\frac{\sigma^*(N)}N\ll\frac{1}{\sqrt{m\log m}}.
$$
The earlier oversupply of 3 still occurs: all primes above $\sqrt{2B-1}$ are singletons, while the target $t_3$ is $O(\log B)$.

For three individual cutoffs the direct integer comparisons in [verify_closed_limit.py](verify_closed_limit.py) give the following sample. Here $x_B$ is the first cutoff attaining the reserved margin at that $B$, before any running-maximum adjustment. The last column is rounded for display only.

| $B$ | $x_B$ | Anchors | Exact $a$ | $2-\sigma^*(N)/N$ |
|---:|---:|---:|---:|---:|
| 10000 | 14641 | 1125 | 2427 | 0.1007240079 |
| 40000 | 51529 | 3898 | 8375 | 0.05536978212 |
| 100000 | 120409 | 8929 | 19131 | 0.03698983494 |
