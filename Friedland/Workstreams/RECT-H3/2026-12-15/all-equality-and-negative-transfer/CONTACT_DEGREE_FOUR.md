# Uniform high-rank consequence of contact shadows

See [CONTACT_SHADOW.md](CONTACT_SHADOW.md) and [COMPRESSED_SUPPORT.md](COMPRESSED_SUPPORT.md) for the two inputs.

## A degree-four estimate at every $c$ for $p\ge211$

Use the preceding local contact-shadow theorem. Let $N=ab$, $B_t=\binom{t+3}4$. By the improved support bounds $a\le3p+2$, $b<3p^2$, for every $p\ge211$ one has
$$
 N-p <3p^2(3p+2)-p \le B_p .
$$
Indeed after multiplication by $24/p$ the difference on the right is $p^3-210p^2-133p+30$, positive for $p\ge211$ and negative at $210$. Thus $211$ is the first threshold for this particular coarse dimension comparison, not necessarily optimal for the mathematical conclusion.

Suppose $p<c$ and write $n=N-p$, so $r\ge N/3$. We claim
$$
 g_\rho(n)+(p-\rho)r\ \ge\ (p+4)n/5 .\tag{1}
$$
If $\rho<2p/5$, the trivial $g_\rho(n)\ge n$ suffices. For $2p/5\le\rho\le p/2$ use $\binom{\rho+5}6/B_p\ge(2/5)^6p^2/30>1$, so normalized monomial growth in degree six gives $g_\rho(n)\ge(\rho+6)n/7$. Now $(\rho+6)/7+(p-\rho)/3\ge(p+4)/5$.

For $\rho\ge p/2$ and $n\le B_\rho$ degree four suffices. Otherwise $\binom{\rho+4}5/B_p\ge p/160>1$. The first $n$ lex monomials in degree five consist of the $B_\rho$ multiples of the first variable, then $n-B_\rho$ monomials in the remaining $\rho-1$ variables. Taking the first block's whole shadow and the second block's shadow **in the remaining variables only** gives disjoint contributions
$$
 \frac{g_\rho(n)}n\ \ge\ \frac{\rho+4}{n}
 \left(\frac{B_\rho}5+\frac{n-B_\rho}6\right)
 \ge\frac{\rho+4}{30}\left(5+\frac{B_\rho}{B_p}\right).
$$
For $f(t)=(t+4)B_t/B_p$ one has $f(t)-f(t-1)=5B_t/B_p\le5$ for $1\le t\le p$, hence $f(\rho)\ge5\rho-4p+4$. Substitution proves (1).

Since $2w+j=2k+\lambda+p-\rho$, the local shadow test and $\nu>0$ therefore give
$$
 \boxed{\quad(2k+\lambda)r < \tfrac45(p-1)(N-p)+pc.\quad}\tag{2}
$$
This does not assume $h\ge d_k$, nor containment.

### Consequences at arbitrary large ranks

For all $p\ge211$ we have $6p\ge5k$; when $c\ge L$ we have the stronger $9p>10k-6$. The conclusions are immediate for $p=c$ since $c>b>k$ and $L\ge2k$. For $p<c$ and $c\ge L$, use $p>k$ from the earlier contact theorem, $2r\ge N+c-L$ and $c\le N$ in (2) to get
$$
 (10k-9p+4)N<5kL<10N .
$$

For the other case assume $6p<5k$ and $b+1\le c<L$. The function $2kx/(L+x)-px/N$ is concave in $x$. At $x=b+1$ it exceeds $2k/3-p/k$, since $(b+1)/(ab)\le(k+2)/(k+1)^2<1/k$. By integrality $5k\ge6p+1$, so $2k/3-p/k>4p/5+2/15-5/6>4(p-1)/5$. At $x=L$ it is at least $k-2p/(k+1)>4(p-1)/5$. Both endpoints contradict (2), proving the claim. These inequalities rule out whole joint-rank regimes, but not all unbounded $p$.
