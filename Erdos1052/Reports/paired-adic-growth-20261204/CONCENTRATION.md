# A quadratic lower bound in the fractional size of a source factor

This refines the arithmetic lemma in [SOURCE_ROOTS.md](SOURCE_ROOTS.md).
It supplies an explicit coefficient; the threshold in the exponent is
still ineffective.

Let $b$ be a fixed prime and $S_f$ a fixed finite set of primes containing
$b$. Put $A=n\log b$. For $p\mid b^n+1$ prime, let $J_S(p)$ be the
part of $p+1$ away from $S_f$. For each fixed $t\in(0,1]$ and all
sufficiently large $n$, uniformly in the choice of $p$,

$$
\log p\ge t A \quad\Longrightarrow\quad
\log J_S(p)>\frac{t^2}{100000}\,A. \tag{1}
$$

**Proof.** Suppose there is a sequence violating (1) with $n\to\infty$.
As in the companion note set $x=b^{2n},\,y=p+1$. The height of the pair
is $2A$ and its off-$S$ height is $\log J_S(p)$. Apply Theorem 3.6
in Xiao's preprint to $X-1,Y-1$, in dimension two, with
$\delta=t^2/190000$. The off-$S$ height is strictly below $\delta(2A)$.
The theorem's coefficient is $6(1+1)2^2=48$, and
$h(x)+h(y)\le4A$. Outside its fixed proper Zariski closed exceptional set
we obtain $\log p<192\sqrt{\delta}\,A<tA$. Thus the sequence belongs
to the exceptional set. No quantitative estimate for the later
replacement of that set by cosets enters this proof.

Choose a nonzero polynomial $P(X,Y)$ vanishing on this set in the torus.
Clearing Laurent monomials and denominators, and taking a product of
Galois conjugates if needed, gives integer coefficients. Remove its
largest common power of $Y$ so $Q(X)=P(X,0)\ne0$. As $P(x,y)=0$,
$y\mid Q(x)$. The finitely many $n$ with $Q(b^{2n})=0$ can be omitted.

For each $\ell\in S_f$ with $\ell\ne b$, one has

$$
v_\ell(Q(b^{2n}))\log\ell=o(A). \tag{2}
$$

To see this, remove any power of $X$ from $Q$; this leaves the valuation
at $\ell$ unchanged. A nonzero constant satisfies (2) directly. For
positive degree $d$, apply Xiao's Theorem 3.5 in dimension one to the
remaining polynomial, whose constant term is nonzero, at the exact
$S$-unit $b^{2n}$. Here $S=S_f\cup\{\infty\}$. For every fixed
$0<\delta'<1$, the exceptional set in the one-dimensional torus is
finite. The sum of the nonnegative negative-local-log terms at $S$ is
at most $4d\delta' h(b^{2n})=8d\delta' A$ outside this set.
The term at $\ell$ is the valuation in (2). Letting $\delta'$ tend
to zero gives (2). The proof works with a single fixed $Q$ while
$\delta'$ varies.

Write $p+1=b^wU$ with $b\nmid U$. By (2), the total contribution of
primes of $S_f$ other than $b$ to $\log U$ is $o(A)$, so

$$
\log U=\log J_S(p)+o(A)\le\frac{t^2}{100000}A+o(A).
$$

If $U=1$, the pure powers in the companion note give only $p=2$ or
$p=3$. For $U\ge2,\,w\ge1$ write $n=kw+r$, $0\le r<w$. From
$b^w U\equiv1\pmod p$ and $b^n\equiv-1\pmod p$ we get
$p\mid U^k+b^r$. The latter integer is positive. Therefore

$$
U^k\ge p-b^r\ge b^wU-1-b^{w-1}\ge b^w,
\qquad
(w\log b)^2\le A\log U.
$$

The last square bound is automatic when $w=0$. Hence

$$
t\le\frac{\log p}{A}
<\frac{\log(p+1)}A
\le\sqrt{\frac{\log U}A}+\frac{\log U}A
\le\frac{t}{\sqrt{100000}}+\frac{t^2}{100000}+o(1),
$$

which is impossible for fixed $0<t\le1$. This proves (1).

## Cost of concentration across the entire source

Use either source $(b,n)$ of the exact FiveSupport equation, with
$S_f=\{2,5\}$ and the notation $R_b,M_b$ from the companion note.
As $n\to\infty$ along exact balances, the unconditional implication is

$$
\liminf_{n\to\infty}
\left[
 \frac{\log M_b}{A}
 -
 \frac1{100000}
 \sum_{p\in R_b}\left(\frac{\log p}{A}\right)^2
\right]\ge0. \tag{3}
$$

List the normalized logarithms $z_i=(\log p_i)/A$ in descending order
and extend by zeros. The squarefree source identity gives
$S_n=\sum_i z_i=1+O(\log(n+1)/n)$. Fix $k$. Along any sequence on which
the expression in (3) approaches its lower limit, take a subsequence
such that $z_i\to u_i$ for $1\le i\le k$. Every $u_i$ lies in $[0,1]$.
For each $u_i>0$, (1) for every fixed $t<u_i$ gives
$\liminf (\log J(p_i))/A\ge u_i^2/100000$. For $u_i=0$ use
nonnegativity, counting missing roots with formal $J=1$. Summing the
first $k$ terms is valid since $k$ is fixed. The tail satisfies

$$
\sum_{i>k}z_i^2\le z_{k+1}S_n\le S_n^2/(k+1).
$$

Therefore the lower limit in (3) is at least $-1/(100000(k+1))$.
Let $k$ tend to infinity. In particular, for every fixed $K\ge1$,
along any unbounded-exponent sequence with $|R_b|\le K$, Cauchy's
inequality gives

$$
\liminf_{n\to\infty}\frac{\log M_b}{n\log b}
\ \ge\ \frac1{100000K}. \tag{4}
$$

The error in (3) has no explicit rate. If the normalized root mass
spreads over increasingly many individually small primes, its sum of
squares can tend to zero. Formula (3) does not exclude this case.

Reference: Zheng Xiao, Math. Z. **306** (2024), article 61.
The displayed constants use Theorems 3.5 and 3.6 in the author's v3
preprint. [Article](https://doi.org/10.1007/s00209-024-03453-4).
[Preprint](https://arxiv.org/pdf/2110.01751).
