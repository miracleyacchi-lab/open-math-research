# A polylogarithmic-over-rank upper bound on the gap in the odd-source closed model

For every $\epsilon>0$ and every sufficiently large integer $m$, there exists a deficient integer $N$ with exactly $m$ anchors, exact dyadic balance, and complete prime-support closure for each odd source, such that
$$
 0<2-\frac{\sigma^*(N)}{N}
 \ll_{\epsilon}\frac{(\log m)^{21/19+\epsilon}}{m}.
$$
Here the binary correction is included in the measured gap. The construction produces a large oversupply at 3, so imposing the odd target multiplicities changes the problem. The argument uses prime gaps only to tune the exponents of sources already present in the support.

## Adjusting repeated exponents without changing rank

Start with the prescribed-rank configuration in [CLOSED_LIMIT.md](CLOSED_LIMIT.md). Its odd support is all odd primes $p\le B$, its cutoff satisfies $B/2<X_B<2B$, and $m\asymp B/\log B$. Its odd abundancy $F$ is deficient by $O(B^{-1/2})$, with remaining margin at least a positive constant times $B^{-1/2}$. If an interpolated rank was used, the exceptional prime restored to exponent one has square greater than $B/2$.

For $k\ge3$ let $Y=B^{1/k}$ and choose primes in
$$ I_k=[(B/4)^{1/k},\ (B/3)^{1/k}]. $$
For the stages below all $Y$ tend to infinity. Every such prime has $p^k\le B/3<X_B$ and $p^{k+1}\ge (B/4)p>2B$, hence initial exponent exactly $k$. The bands are disjoint because this initial exponent is unique. The exceptional interpolating prime has size greater than $\sqrt{B/2}$ and belongs to none of them.

Reducing the exponent from $k$ to $k-1$ multiplies the odd product by
$$ \frac{p^k+p}{p^k+1}=1+\frac{p-1}{p^k+1}. $$
The relative increment is bounded above and below by absolute constant multiples of $Y/B$, uniformly in $k$. Both old and new exponents are at least two and the new source $p^{k-1}+1$ is still within the odd-source support bound. Thus each adjustment preserves the exact number of anchors and odd-source prime closure. We set $a$ from the dyadic budget after making all adjustments.

Aim for $T=2-1/B$. Given an upper bound $C B^{1/(k-1)}/B$ on the current deficiency, it suffices to have more than a suitable constant times
$$ B^{1/(k-1)}/Y=Y^{1/(k-1)} $$
available primes in $I_k$. Indeed the current product is between 1 and $T$, so the absolute increments are also comparable to $Y/B$. Add successive increments until the next one would overshoot $T$ (if equality is reached, stop). The available total exceeds the initial distance, and the remaining distance to $T$ is bounded by an absolute constant times $Y/B$. The same constant works at **every** output stage because it is just an upper bound on a single increment. The input at $k=3$ is supplied by the square-root estimate above.

For each fixed $k$, the prime number theorem gives $\#\{p\in I_k\}\asymp_k Y/\log Y$, more than required. Thus stopping after any fixed $k$ already gives deficiency $O_k(B^{-1+1/k})$, using only the ordinary prime number theorem beyond the starting construction.

## Continuing the refinement uniformly

Set $L=\log B$, fix $\kappa>40/19$, and continue through
$$ K=\left\lfloor\frac{L}{\kappa\log L}\right\rfloor. $$
Here $Y\ge L^{\kappa}$ for $k\le K$. The interval $I_k$ has length comparable to $Y/k$ with absolute constants: apply the mean value theorem to $e^{-u/k}$ between $u=\log3$ and $u=\log4$. The consecutive-prime gap bound of Baker, Harman and Pintz, or its short-interval formulation, gives
$$ \#\{p\in I_k\}\gg Y^{19/40}/k $$
when the expression on the right tends to infinity. For example, pack disjoint subintervals of length $C Y^{21/40}$ for an appropriate fixed $C$. Each contains a prime by that theorem, and $21/40=0.525$. [Baker, Harman and Pintz, *The difference between consecutive primes, II*, Theorem 1](https://doi.org/10.1112/plms/83.3.532)

Choose a fixed $k_0$ sufficiently large that $\kappa(19/40-1/(k_0-1))>1$. For $k_0\le k\le K$,
$$
 \frac{Y^{19/40}/k}{Y^{1/(k-1)}}\ge
 \frac{L^{\kappa(19/40-1/(k_0-1))}}{k}\longrightarrow\infty
$$
uniformly. The finitely many smaller stages use the fixed-$k$ estimate. At the last stage $B^{1/K}=(1+o(1))L^{\kappa}$, so the final odd gap lies between $1/B$ and $O_{\kappa}(L^{\kappa}/B)$.

The recomputed dyadic exponent is at least $\pi(B)-2$, since every odd block gives at least one dyadic unit. Thus the binary factor $1+2^{-a}$ preserves strict deficiency and this upper bound. Finally $B\asymp m\log m$ and $\log B\asymp\log m$. Taking $\kappa=40/19+\epsilon$ gives the claimed exponent $\kappa-1=21/19+\epsilon$. All odd primes above $\sqrt{2B-1}$ remain singleton sources, so the oversupply of 3 proved in [CLOSED_LIMIT.md](CLOSED_LIMIT.md) is still present.
