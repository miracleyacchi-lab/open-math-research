# The height of an individual source prime and the number of true roots

## Arithmetic lemma

Fix a prime base $b$ and a finite set $S_f$ of rational primes containing $b$.
For a prime $p\mid b^n+1$, let $J_S(p)$ be the part of $p+1$ coprime to
the primes in $S_f$, with multiplicities. All logarithms are natural.
For every $\eta>0$ there are $\delta>0$ and $N$ such that

$$
n\ge N,\quad p\mid b^n+1,\quad \log p\ge\eta n
\quad\Longrightarrow\quad \log J_S(p)\ge\delta n.
$$

Consequently, along any sequence with $n\to\infty$,
$\log J_S(p)=o(n)$ implies $\log p=o(n)$. The constants are uniform in
$p$ and in all prime factors of $J_S(p)$. The argument gives no numerical
threshold.

**Proof.** Work over the rationals with $S=S_f\cup\{\infty\}$.
Set $x=b^{2n}$, $y=p+1$. The point $(x,y)$ has height
$H=\log\max(x,y)=2n\log b$, since $p+1\le b^n+2\le b^{2n}$.
Its off-$S$ height in Xiao's Definition 1.2 is exactly $\log J_S(p)$.
Indeed at each prime outside $S_f$, $x$ is a unit and $y$ is integral,
so only the inverse contributes, with local height $v_\ell(y)\log\ell$.
Moreover $p\mid x-1$ and $y-1=p$, so the ordinary gcd is exactly $p$.

Apply Theorem 1.3 of Xiao to $f(X,Y)=X-1$ and $g(X,Y)=Y-1$, which
are coprime and both nonzero at the origin. For each $\epsilon>0$
the theorem supplies $d>0$ and a proper Zariski closed exceptional set
in the two-dimensional torus. If the off-$S$ height is at most $dH$,
then $\log\gcd(x-1,y-1)<\epsilon H$ outside that set. The theorem allows
the set to be chosen as a union of positive-dimensional torus cosets.
In dimension two these comprise finitely many curves. Each irreducible
one-dimensional coset is an irreducible component of the proper closed
set. A curve has an equation $x^i y^j=c$ for a nonzero integer pair
$(i,j)$, with $c\ne0$. Any such curve meeting our sequence has
$c\in\mathbb Q$.

Write $c=A/B$ in lowest terms. Since $x\equiv y\equiv1\pmod p$,
clearing denominators gives $A\equiv B\pmod p$, including for negative
exponents. A coset with $c\ne1$ therefore allows only finitely many
primes $p$. If $c=1$, then $x,y>1$ force both exponents to be
nonzero and of opposite sign. Unique factorization implies $p+1=b^k$
for some positive integer $k$. If $b$ is odd this forces $p=2$.
If $b=2$, primality of $p=2^k-1$ forces $k\ge2$ to be prime.
The order of 2 modulo $p$ is exactly $k$, since it divides $k$
and is not 1. Divisibility $p\mid 2^n+1$ forces this order to be even.
Thus $k=2$ and $p=3$. All cosets together allow a finite set of
exceptional prime values, even though an individual small prime can
divide $b^n+1$ for infinitely many $n$.

Take $\epsilon=\eta/(2\log b)$ and take $N$ large enough to avoid the
finite exceptions whenever $\log p\ge\eta n$. If $\log J_S(p)\le dH$,
the gcd inequality now contradicts $\log p\ge\eta n$.
Taking $\delta=2d\log b$ proves the claim. This proof uses Xiao's
existence statement and does not compute its exceptional set.

Reference: Zheng Xiao, *Greatest common divisors for polynomials in almost
units and applications to linear recurrence sequences*, Math. Z. **306**
(2024), article 61. See Definition 1.2, Theorem 1.3 and Corollary 3.7.
[Published article](https://doi.org/10.1007/s00209-024-03453-4).
[Author's preprint, version 3](https://arxiv.org/pdf/2110.01751).

## Both sources of the FiveSupport equation

Assume the exact balance

$$
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p
$$

for positive $a,e$ and a finite set $P$ of distinct primes excluding 2 and 5.
For $(b,n)=(2,a)$ or $(5,e)$, let $R_b$ consist of the prime
divisors of $b^n+1$ other than 2 and 5 (its ordinary true roots).
Set $J(p)=(p+1)/(2^{v_2(p+1)}5^{v_5(p+1)})$ and
$M_b=\prod_{p\in R_b}J(p)$. In the forest these are precisely the
immediate ordinary child products. Any convention removing a fixed
ordinary root or component with fixed labels changes this direct-root
product by at most a constant factor and the root count by at most a
constant. The lemma applies to each root with $S_f=\{2,5\}$.

Each prime in the left side other than 2 and 5 belongs to $P$ and
occurs with multiplicity one by the balance on the right. Its
contribution to the source is squarefree. For $b=5$, $v_2(5^e+1)=1$.
For $b=2$, the other base 5 divides $2^a+1$ only if $a=2u$ with
$u$ odd, in which case LTE gives $v_5(2^a+1)=1+v_5(u)$.
It follows, for both sources, that

$$
\sum_{p\in R_b}\log p=n\log b+O(\log(n+1)).
$$

Thus $n\to\infty$, $\log M_b=o(n)$ implies

$$
\max_{p\in R_b}\log p=o(n),
\qquad |R_b|\to\infty .
$$

The first conclusion is uniform because every $J(p)\le M_b$. For the
second, bounded root count along a subsequence would give a sum $o(n)$,
contradicting the displayed source mass. For any fixed $K\ge1$, all
sufficiently large $n$ with $|R_b|\le K$ satisfy
$\log M_b\ge\delta_K n$ for some $\delta_K>0$. Indeed the largest
root has $\log p\ge n\log b/(2K)$ once the error is small.
The same proof works for any ordinary squarefree subproduct whose
logarithm is bounded below by a fixed positive fraction of $n$.
The hypotheses can allow polynomial $M_b$ of arbitrary fixed degree.

For instance, in the odd-$e$ branch with $a=2q$, $q>5$ prime,
the pre-existing disjoint signed factors of $(2^{2q}+1)/5$ are
$N_q$ and $C_q/5$, where $N_q,C_q=2^q\mp2^{(q+1)/2}+1$
with sign chosen so that 5 divides $C_q$.
Each has logarithm $q\log2+O(1)$. If $\log M_2=o(q)$, each sign
therefore requires a number of distinct true roots tending to infinity
as $q\to\infty$, including in both residual prime classes. If one
such sign has boundedly many nonleaf roots along a subsequence, its
leaf count $L\to\infty$. Every ordinary prime in the two signs has
order of 2 equal to $4q$. In fact the order divides $4q$ but not
$2q$ and the only possible smaller order is 4, whose only prime is 5.
Consequently $p\equiv1\pmod{4q}$ and a leaf satisfies $p+1=2\cdot5^w$.
The exponents $w$ are distinct, positive multiples of
$t=\operatorname{ord}_q(5)$ since $q\mid5^w-1$. With $5^w\le p$ we get
$tL(L+1)\log5/2\le\sum_{\mathrm{leaves}}\log p=O(q)$.
In particular $t=o(q)$ on that subsequence. The bounded-nonleaf
hypothesis is separate from the subexponential child-product hypothesis.

The original finiteness question and the unconditional bounds on the two
source exponents remain open. The count statement uses squarefreeness in
the FiveSupport model. Without that hypothesis the arithmetic lemma still
applies to each prime divisor. None of the five known finite examples is
excluded by these asymptotic implications. No Lean verification of Xiao's
external theorem or of this application is claimed.
