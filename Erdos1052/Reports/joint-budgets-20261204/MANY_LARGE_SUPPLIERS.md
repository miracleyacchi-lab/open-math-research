# Reciprocal mass of repeated primes with many distinct singleton suppliers

Let $N$ be unitary perfect with least repeated odd prime $R$. As in [the anchor-count estimate](ANCHOR_COUNT.md), let $\mathcal L$ be the non-Mersenne singleton leaves, so the odd part of each $p+1$ for $p\in\mathcal L$ consists of repeated odd bases of $N$. Define
$$ b(r)=\#\{p\in\mathcal L:r\mid p+1\}. $$
This counts distinct supplying singleton primes, and $b(r)\le t_r=v_r(N)$ by exact unitary supply. Every leaf except possibly the one prime $2r-1$ counted at $r$ is an anchor: if a counted leaf $p$ is regular then $p+1=2q$ with $q$ odd prime and $r=q$.

Fix $0<\beta<1$ and set $T(r)=\exp(\exp((\log r)^\beta))$. Define the set of repeated primes $H=\{r:b(r)>T(r)/r^2\}$, and put $\delta_H=\sum_{r\in H}1/r$. Then
$$
 \boxed{\displaystyle\delta_H\ge(\beta^{-1}-1)\log\log R-O_\beta(1).}
$$
In particular an unbounded family with $R\to\infty$ must have a diverging sum of reciprocals contributed by repeated primes which each receive this many separate singleton supplies. Their exponents satisfy the same lower bound. This strengthens both the unsigned mass requirement on all repeated primes and the [individual large-supplier condition](ROUGH_LEAVES.md).

**Proof.** Write $G(x)=\exp((\log\log x)^{1/\beta})$; $T$ and $G$ are inverse on a sufficiently large half-line. Discard all leaves $p$ admitting some $r\notin H$ dividing $p+1$ with $r\le G(p)$. Their combined reciprocal mass is at most $\sum_{r\ge R,r\notin H} b(r)/T(r)\le\sum_{n\ge R}n^{-2}=o(1)$. This is valid even when several such primes divide one leaf. The remaining leaves still have absolute positive reciprocal mass for all sufficiently large $R$, by the pure-singleton gap.

For a dyadic interval $x\le p<2x$ with $x\ge R$, odd primes up to $x^{1/16}$ exclude residue zero. Also exclude $-1$ at odd primes $\ell<y=\min(x^{1/16},\max(R,G(x)))$, except for $\ell\in H$. A prime below $R$ cannot divide $p+1$; for larger $\ell\le G(x)\le G(p)$ its presence would have discarded $p$ unless $\ell\in H$. Use the same truncated divisor sum and the same absolute expected-log bound as in [the mixed sieve](ANCHOR_COUNT.md). The Euler loss compared to omitting both classes up to $y$ is at most
$$
 \prod_{R\le\ell<y,\,\ell\in H}\frac{\ell-1}{\ell-2}
 \ll \min\!\left(e^{\delta_H},\max(1,\log y/\log R)\right).
$$
Indeed the logarithm of a factor equals $1/\ell+O(1/\ell^2)$. The two bounds follow by summing over $H$ or over all primes in the interval. Mertens' estimate supplies an absolute constant uniform in both endpoints.

When $R\le x<R^{16}$, $y=x^{1/16}$ and the dyadic reciprocal estimates sum to $O(1/\log R)$ for large $R$. For $x\ge R^{16}$ and $R$ large in terms of $\beta$, one has $G(x)<x^{1/16}$, hence $\log y=\max(\log R,(\log\log x)^{1/\beta})$. The reciprocal mass per dyadic interval is bounded by an absolute constant times
$$
 \frac{1}{\log x}\min\!\left(\frac1{\log R},
             \frac{e^{\delta_H}}{\max(\log R,(\log\log x)^{1/\beta})}\right).
$$
Sum by comparison with the integral for $u=\log\log x$; the integrand decreases and the first interval contributes $O(1/\log R)$. Splitting at $u_*=(e^{\delta_H}\log R)^\beta$ gives a total upper bound $O_\beta(e^{\beta\delta_H}(\log R)^{\beta-1})$. It must exceed a fixed positive constant, yielding the boxed result. Independent checks covered the orientation of the inverse function, both sieve cutoffs and the convergence threshold $\beta<1$.

For comparison, if $T(r)=\exp((\log r)^B)$ for fixed $B>1$, the same estimate uses $\log G(x)=\exp(u/B)$. The integral is $O_B((1+\delta_H+\log\log R)/\log R)$, so $\delta_H\gg_B\log R$ for large $R$. The dependence on $B$ cannot be dropped from this argument. In the H2 branch $R=5$ is fixed and no asymptotic exclusion follows from either result.
