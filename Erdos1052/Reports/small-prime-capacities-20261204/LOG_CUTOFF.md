# A lower bound for any universal small-prime detection cutoff

Fix an actual unitary perfect seed $N_0$ with $a_0=v_2(N_0)$ and define
$$
 C_2=\prod_{r>2,\ r\ \mathrm{prime}}\left(1-\frac1{(r-1)^2}\right),
 \qquad K_0=\frac{2 e^{-\gamma} C_2}{\log(1+2^{-a_0})}.
$$
Here $C_2$ is the twin prime constant; no conjecture about twin primes is used. For each $0<c<K_0$, there are strictly deficient integers $n$ with $m\to\infty$, $\sigma^*(n)/n\to2$, the same repeated odd prime powers as the seed, **exact binary valuation and exact valuations at every odd prime $r\le (\log m)^c$ simultaneously**. Every added prime is singleton. There is an actual excess somewhere outside that interval: if all prime valuations of $\sigma^*(n)$ were at most those of $2n$, then $2n/\sigma^*(n)$ would be an integer strictly between 1 and 2.

For $N_0=87360$ the odd part is squarefree and $K_0$ is about 47.8. Combined with [the upper detection theorem](NEAR_CAPACITY.md), the worst-case first overloaded odd prime in the squarefree-odd, nearly perfect class can grow as a power of $\log m$, and is always bounded by some absolute power of $\log m$. The exponents in the two estimates are not identified. For Wall's seed $a_0=18$, the analogous lower-cutoff exponent exceeds 190000 (as a numerical interpretation of the exact constant). Here 5 is repeated. In each family the input is an integer; no input in the construction is claimed to be unitary perfect.

**Uniform supply of singleton choices.** Fix $0<u<v$ and a large prime cutoff $Q$. Put $X=\exp(Q^u)$ and $Y=\exp(Q^v)$. Primes $p$ in $(X,Y]$ whose $p+1$ has no odd prime divisor at most $Q$ satisfy
$$
 \sum_p\log(1+1/p)=(2e^{-\gamma}C_2+o(1))(v-u)
 \qquad(Q\to\infty).                                             \tag{1}
$$
To see this, use upper and lower Bonferroni truncations of inclusion-exclusion in the conditions $p\equiv-1\pmod r$ for odd primes $r\le Q$. Truncate at successive even and odd integers $k\sim16\log\log Q$. At all $t\ge X$, each involved squarefree modulus $d$ is uniquely represented (coefficients of absolute value 1) and $d\le Q^{k+1}< t^{1/3}$ for all large $Q$. By Bombieri–Vinogradov the total error in replacing the count of primes up to $t$ in the reduced classes $-1\bmod d$ by $\operatorname{Li}(t)/\varphi(d)$ is $O(t/\log^4 t)$, uniformly in $t\ge X$, including the ordinary PNT term $d=1$. This is the prime-counting version obtained by partial summation of the usual theorem. For the main coefficients the difference between the upper and lower truncations is at most $S^{k+1}/(k+1)!$ (up to shifting $k$ by one), where $S=\sum_{3\le r\le Q}1/(r-1)=\log\log Q+O(1)$. This is $o(1/\log^2 Q)$ by Stirling's bound. The full product of the local densities is
$$
 V(Q)=\prod_{3\le r\le Q}(1-1/(r-1))
       \sim 2e^{-\gamma}C_2/\log Q
$$
by Mertens' theorem. All products and sums over $r$ here are over primes. Thus the counting function is $(1+o(1))V(Q)\operatorname{Li}(t)$ uniformly on the interval. Partial summation from $X$ to $Y$ gives (1); the boundary terms are $O(1/\log X)$, and replacing $1/p$ by $\log(1+1/p)$ costs $O(1/X)$. [Bombieri–Vinogradov theorem](https://scholar.harvard.edu/files/pspark/files/bv.pdf)

**Selecting the blocks and preserving the binary source.** Choose $v<1/c$ and $u>0$ so that $2e^{-\gamma}C_2(v-u)>\log(1+2^{-a_0})$. The old odd product is $F_0=2/(1+2^{-a_0})$. In increasing order take eligible primes from (1) until the odd product first reaches $2-4/X$. Equation (1) guarantees this crossing. Each factor raises the product by less than $2/X$, so the resulting $F$ satisfies $2-4/X\le F<2-2/X$. The number $s$ selected is $\gg_{N_0}X$, since a fixed positive logarithmic mass was needed. Its added dyadic cost $H=\sum v_2(p+1)$ is at least $s$ and at most $Y\log_2(Y+1)$.

Take a prime $z>\max(Q,2(a_0+H)/a_0)$ less than twice this maximum plus a fixed constant (Bertrand). Set $a=a_0z$. For every odd $r\le Q$, the order of $-2^{a_0}$ modulo $r$ divides $r-1<z$. Consequently $r\mid2^a+1$ if and only if $r\mid2^{a_0}+1$. In the latter case odd-prime LTE gives $v_r(2^a+1)=v_r(2^{a_0}+1)+v_r(z)=v_r(2^{a_0}+1)$. This avoids paying for a common period of all the small primes.

Add $a-a_0-H$ distinct huge primes of binary cost one. CRT and Dirichlet supply them in the progression $1\bmod 4$, $1\bmod r$ for all odd $r\le Q$, and $-1\bmod \ell$ for one fixed prime $\ell>Q$ for this construction. Choose all larger than $Y,2\ell+1$ and so large that their total reciprocal sum is $<1/(10X)$. Each is an anchor because its half-shift is a proper multiple of $\ell$. The odd product now lies between $2-4/X$ and $2-1/X$ for all large $Q$, and the full product still lies below 2 since $a\gg X$. All old odd rows are untouched, the new ones supply nothing to tested odd targets, the binary source has its previous small valuations, and the binary budget is exact by construction. Finally the padding count is $\gg H$, so $m\to\infty$, while $m=O_{N_0}(Y\log Y+Q)$ gives $\log m\le (1+o(1))Q^v$. Since $cv<1$, eventually $(\log m)^c<Q$. This proves the result. Both $Q$ and the list of exact odd valuations now grow along the family, unlike a fixed-list approximation.

The model does not impose full odd-support closure. The [second construction](LOCAL_CAPACITY_LIMIT.md) can enforce exact singleton capacities and close all binary and singleton sources at a fixed list of test primes, while repeated-source outputs still escape. These are separate results.
