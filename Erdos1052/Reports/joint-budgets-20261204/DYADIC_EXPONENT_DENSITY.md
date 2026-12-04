# The two-adic order of repeated exponents on an escaping support

Let $R$ be the least repeated odd prime of a unitary perfect number, and consider a family with $R\to\infty$. For any fixed positive integer $u$, real $B\ge0$, and reduced residue class $a\bmod m$, there are constants $c,c'>0$, depending on $u,B,m$, such that
\[
  \sum_{\substack{r\equiv a\pmod m\\ 2^u\mid v_r(N)\\
                   n(r)>r^B}}\frac1r\ \ge c\log R,\qquad
  \#\{r\equiv a\pmod m:2^u\mid v_r(N),\ n(r)>r^B\}
                      \ \ge\exp(R^{c'}).                             \tag{1}
\]
The sums run over repeated prime bases. Here $n(r)$ counts distinct singleton leaves $p$ with $r\mid p+1$. The requirement $2^u\mid v_r(N)$ concerns the actual exponent in $N$. In particular **a fixed upper bound on $v_2(v_r(N))$ for the repeated odd bases bounds their least base absolutely**, even with no upper bound on their number or on any exponent as an integer.

## Testing a fixed two-adic order with small singleton capacities

Fix $j\ge0$ and choose a finite set $\mathcal Q_j$ of odd primes $q\equiv1\bmod 2^{j+1}$. Once $R>\max\mathcal Q_j$, the valuation at each of these primes in $N$ is zero or one. If $v_2(v_r(N))=j$ and $r\bmod q$ has exact multiplicative order $2^{j+1}$, then $r^{v_r(N)}\equiv-1\bmod q$. Such an $r$ uses one actual copy of $q$ in $\sigma^*(N)$. Thus apart from at most $|\mathcal Q_j|$ exceptions, every repeated $r$ of this two-adic order must avoid the $\varphi(2^{j+1})$ forbidden nonzero residues at every $q\in\mathcal Q_j$.

The Chinese remainder theorem and Mertens' theorem in fixed arithmetic progressions give a relative prime harmonic mass for the allowed classes equal to
\[
 d_j=\prod_{q\in\mathcal Q_j}
              \left(1-\frac{\varphi(2^{j+1})}{q-1}\right).
\]
More precisely their harmonic sum in $[R,X]$ is $d_j\log(\log X/\log R)+o_{\mathcal Q_j}(1)$, uniformly for $X\ge R\to\infty$. This follows by subtracting the two partial prime harmonic sums; the fixed constants cancel. The exceptional suppliers contribute at most $|\mathcal Q_j|/R$. The divergence of the reciprocal sum of primes in the fixed reduced class $1\bmod 2^{j+1}$ lets us make $d_j$ arbitrarily small. This use of prime distribution involves only fixed, finite moduli selected before passing to large $R$. [Mertens' theorem for arithmetic progressions](https://doi.org/10.1016/0022-314X(74)90032-8)

Summing for $0\le j<u$ shows that, for any prescribed $\theta>0$, the repeated bases with $2^u\nmid v_r(N)$ have harmonic sum at most $\theta\log(\log X/\log R)+o_{u,\theta}(1)$ in $[R,X]$. This bound applies with uniform $X$ and without restrictions on the rest of the support.

## Intersection with heavy suppliers and an arbitrary progression

Let $\mathcal H$ denote the heavy primes $n(r)>r^B$, and let $M$ be the total harmonic sum restricted to those also in the requested progression and with $2^u\mid v_r(N)$. All other heavy primes lie outside the progression or have low two-adic order. Choose $\theta<1/(2\varphi(m))$. By the preceding estimate and the fixed-progression Mertens theorem for the complement of $a\bmod m$, for some fixed $\gamma<1$ and uniformly in $X\ge R$,
\[
 \sum_{\substack{r\le2X\\r\in\mathcal H}}1/r
     \le M+\gamma\log\frac{\log(2X)}{\log R}+o(1).
\]
In the [largest-factor sieve](REPEATED_MASS.md), the log mass in a dyadic range is bounded by
\[
 \ll_{B,u,m}
 \frac{\min\{e^M t^\gamma,t\}}{(\log X)^2},
 \qquad t=\log(2X)/\log R .
\]
The crossover is $t=e^{M/(1-\gamma)}$. The portion below it contributes $O((1+M)/((1-\gamma)\log R))$ using the $t$ bound. The portion above it contributes $O(1/((1-\gamma)\log R))$ using the $e^Mt^\gamma$ bound. As the total surviving leaf mass is bounded below, $M\gg_{B,u,m}\log R$. The unrestricted prime harmonic sum up to $\exp(R^{c'})$ then gives the cardinality estimate in (1) by the same argument as for heavy primes alone.

On the intervals on which the heavy primes occupy a fraction $1-o(1)$ of the available prime harmonic mass, the repeated bases with $2^u\mid v_r(N)$ also occupy a fraction $1-o(1)$. Indeed the limsup of the excluded fraction is at most any stipulated $\theta>0$. This gives simultaneous concentration in the number of distinct suppliers and in the divisibility of the prime-power exponents. It still leaves open the case of a fixed repeated odd base.
