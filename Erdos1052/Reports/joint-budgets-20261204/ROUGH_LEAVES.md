# Rate at which repeated bases must receive distinct singleton suppliers

Suppose $N$ runs through unitary perfect numbers whose nonempty set of repeated odd prime bases has least element $R\to\infty$. Give each singleton vertex $p$ one singleton child dividing $p+1$, when available. A leaf has $p+1=2^h d$ with $d$ supported on the repeated odd bases. For $d>1$, assign the leaf to its least odd factor $r\mid d$. Let $b_r$ be the number of distinct leaves so assigned. Every assignment contributes at least one actual copy of $r$ to $\sigma^*(N)=2N$, so
\[
                      b_r\le v_r(N).
\]

Let $U(x)$ be increasing eventually, tending to infinity, with $3\le U(x)\le x^{1/16}$ for sufficiently large $x$. Suppose that
\[
                 \int^\infty \frac{dx}{x\log x\,\log U(x)}<\infty.    \tag{1}
\]
For clarity take $U$ continuous and strictly increasing on a tail and write $V=U^{-1}$ there. Then, along any such family,
\[
        \liminf_{R\to\infty}\ \sum_{r}\frac{b_r}{V(r)}
                          \ \ge\ 10^{-14}.                           \tag{2}
\]
The absolute constant is intentionally conservative; how large $R$ must be can depend on $U$. The sums use only actual repeated prime bases. The theorem concerns distinct singleton suppliers, even when a single leaf's $p+1$ contains a large power of $r$.

For example, fix $0<\beta<1$ and take $\log U(x)=(\log\log x)^{1/\beta}$. In every sufficiently late member of the family some repeated prime $r$ satisfies
\[
          b_r>\frac{\exp(\exp((\log r)^\beta))}{r^2}.
\]
In particular no such family has all $v_r(N)$ bounded by any fixed quasipolynomial $\exp((\log r)^C)$. A more precise iterated-logarithm consequence is
\[
 \lim_{R\to\infty}\max_{\substack{r:\ b_r\ge3}}
  \frac{\log\log b_r\,\log\log r\,(\log\log\log r)^{1+\eta}}{\log r}
   =+\infty\qquad(\eta>0).                                          \tag{3}
\]

## How much abundancy must come from the leaves

Put $Y=R-1$. The odd prime bases of $N$ at most $Y$ are all singleton and form a hereditary unit-capacity set. At $a\le43$ the certified interval directly gives $T_a-F(P)>10^{-12}$. At $a\ge44$ apply the interval below 2, subtracting $2-T_a<1.2\cdot10^{-13}$. Thus in all cases the omitted log mass is
\[
       \log\bigl(T_a/F(P)\bigr)\ \ge\ (T_a-F(P))/T_a
                     \ >\ 4\cdot10^{-13}.
\]
The whole repeated-block log mass is at most $\sum_{r\ge R}r^{-2}=O(1/R)$. The log contribution beyond $Y$ from Mersenne-started chains is at most $(2\log_2(Y+1)+4)/(Y-1)$. Both tend to zero. Therefore non-Mersenne-started chains have total log mass at least $3\cdot10^{-13}$ for $R$ large. A chain starting at $p=2^h d-1$ costs at most $2/(2^h d-2)\le4/(2^h d)$. [Hereditary gap and decomposition](SQUAREFREE_GAP.md)

## A uniform sieve for the odd part of a leaf successor

Write $P^-(d)$ for the least prime factor of $d>1$. The total log contribution of leaves satisfying $P^-(d)>U(d)$ is $o_U(1)$ as $R\to\infty$. To see this, in $D\le d<2D$ put $z=D^{1/16}$ and $y=U(D)\le z$. At odd primes $\ell\le z$ reject $d\equiv2^{-h}\bmod\ell$, because $2^h d-1$ is prime and exceeds $z$. At $\ell\le y$ also reject $d\equiv0\bmod\ell$, because $P^-(d)>U(d)$. The two classes are distinct. Uniformly in $h$ the surviving $d$ number
\[
                       O\!\left(\frac{D}{\log D\,\log y}\right).       \tag{4}
\]

Here are details of uniformity in the coefficient. Let $\nu(\ell)\in\{1,2\}$ be the number of exclusions and use the standard omitted-classes large sieve with $L=\lfloor\sqrt D\rfloor$. The denominator is the sum for squarefree $j\le L$ of $\prod_{\ell\mid j}\nu(\ell)/(\ell-\nu(\ell))$ over the chosen primes. To bound it from below, choose each $\ell$ independently with probability $\nu(\ell)/\ell$. The resulting divisor has expected logarithm at most $2\log z+O(1)$ by the prime Mertens estimate. Markov's inequality gives at least half the total mass on $j\le L$ for $D$ large. The denominator is therefore at least half of $\prod(1-\nu(\ell)/\ell)^{-1}$. The odd primes up to $z$ give a factor $\gg\log z$, with the second omission giving an additional $\gg\log y$ since $(\ell-1)/(\ell-2)\ge(1-1/\ell)^{-1}$. The sieve numerator is $O(D+L^2)$. This proves (4) independently of the residue choice $2^{-h}$. [Yamada, Lemma 1](https://math.colgate.edu/~integers/u91/u91.pdf#page=5)

Every $d>1$ under consideration is at least $R$. Multiply (4) by $4/(2^hD)$ and sum in $h\ge1$, then over dyadic $D\ge R$. Condition (1) and monotonicity of $U$ make this dyadic sum tend to zero.

## Assigning the complement to actual prime factors

For any remaining leaf, its assigned $r=P^-(d)$ satisfies $r\le U(d)$, whence $d\ge V(r)$. The log cost of this entire chain is at most $4/V(r)$. Summing over the distinct leaves and recalling the positive lower bound on their joint log mass proves (2).

If every assigned repeated $r$ had $b_r\le V(r)/r^2$, the sum in (2) would be at most $\sum_{r\ge R}1/r^2=o(1)$. This proves the first example. To obtain (3), write $u=\log\log x$ and choose
\[
              \log U(x)=c\,u\log u\,(\log\log u)^{1+\eta}
\]
on a sufficiently large tail, where $c>0$ is arbitrary. Condition (1) becomes the convergence of $\int^\infty du/[c u\log u(\log\log u)^{1+\eta}]$. Direct substitution into the monotone inverse gives
\[
 \log\log V(r)\sim
   \frac{\log r}{c\log\log r\,(\log\log\log r)^{1+\eta}} .
\]
Dividing $V(r)$ by $r^2$ does not change this asymptotic for its double logarithm. Thus for all sufficiently large $R$ the maximum in (3) exceeds $(1-o(1))/c$. Taking arbitrarily small fixed $c$ proves (3). Iterating logarithms in (1) gives further variants.

This argument applies when the least repeated base escapes to infinity. A family containing a fixed repeated prime, such as 5, need not satisfy that hypothesis.
