# Harmonic density and the number of repeated primes with many suppliers

Let $R$ be the least repeated odd prime base of a unitary perfect number. For each repeated $r$, write $n(r)$ for the number of distinct singleton leaves $p$ with $r\mid p+1$, where a leaf has no singleton divisor of $p+1$. A leaf may count for several $r$ here. Always $n(r)\le v_r(N)$, by the exact supply at $r$. For any fixed $B\ge0$ put
\[
 {\cal H}_B=\{r:\ r\text{ is repeated and } n(r)>r^B\},\qquad
 H_B(X)=\sum_{\substack{r\in{\cal H}_B\\r\le X}}\frac1r,\quad
 H_B=H_B(\infty).
\]

For $R$ sufficiently large in terms of $B$,
\[
 \boxed{\quad H_B\gg_B\log R,\qquad
             |{\cal H}_B|\ge\exp(R^{c_B})\ \text{for some }c_B>0.\quad} \tag{1}
\]
This counts different repeated bases, each receiving more than $r^B$ distinct leaf suppliers. Restricting the number of repeated odd bases, their total reciprocal mass, or the total reciprocal mass of those with this many suppliers each prevents $R$ from escaping. A fixed repeated base is compatible with the result.

There is an interval form. For $0<\eta\le1$ and $R$ sufficiently large,
\[
 \sup_{X\ge R}\left(
 H_B(2X)-(1-\eta)\log\frac{\log(2X)}{\log R}\right)
           \ge \log\log R+\log\eta-O_B(1).                         \tag{2}
\]
For example, taking $\eta=(\log\log R)^{-1/2}$ gives a sequence of intervals starting at $R$ on which these repeated primes account for a fraction $1-o(1)$ of the available prime harmonic mass.

## Separating lighter suppliers

A non-Mersenne singleton leaf has $p=2^h d-1$ with $d>1$ supported on the repeated odd bases. The log cost of the full chain from that leaf is at most $4/(2^h d)$. All such chains together cost at least $3\cdot10^{-13}$ when $R$ is sufficiently large. The proof uses the certified forbidden interval for a hereditary singleton prefix and discards the repeated blocks and Mersenne-started tails. [Gap and positive missing mass](ROUGH_LEAVES.md)

Fix $\alpha=1/(B+3)$. If $d$ has a factor $r\notin{\cal H}_B$ with $r\le d^\alpha$, assign the leaf to one such $r$. It has $d\ge r^{1/\alpha}$, and there are at most $r^B$ leaves assigned to this $r$. Their aggregate log cost is at most $4\sum_{r\ge R}r^{-3}=o(1)$. Thus the other leaves still carry positive absolute log mass. Every nonheavy prime factor of any remaining $d$ exceeds $d^\alpha$.

## Sieve on the largest prime factor and exact Euler product

For a remaining $d$ write $d=ms$, where $s$ is the greatest prime factor of $d$. Let $X\le s<2X$, so $X\ge R$ when using dyadic intervals beginning at $R$. For fixed $m,h$, both $s$ and $2^hms-1$ are prime. At odd primes $\ell\le X^{1/16}$, two distinct residue classes for $s$ are forbidden, except at $\ell\mid m$, when only the class zero is forbidden. Neither prime being tested is small enough to coincide with a sieving prime. The omitted-classes large sieve with range $\lfloor\sqrt X\rfloor$ gives
\[
 \#\{s\in[X,2X):s,\ 2^hms-1\text{ prime}\}
   \ll\frac{X}{(\log X)^2}
          \prod_{\substack{\ell\mid m\\\ell\text{ prime}}}
                    \frac{\ell-1}{\ell-2}.                         \tag{3}
\]
The implied constant is independent of the size and factorization of $m$ and of $h$. The expectation bound in the [uniform sieve argument](ROUGH_LEAVES.md) loses nothing when a residue class is omitted from the list of exclusions. The Euler factor loss at $\ell\mid m$ is exactly $(\ell-1)/(\ell-2)$, and its extension to factors above the sieve range only enlarges the estimate. [Yamada, Lemma 1](https://math.colgate.edu/~integers/u91/u91.pdf#page=5)

All prime factors of $m$ lie among the heavy primes at most $2X$ or among the primes in $[X^\alpha,2X]$. For any allowed set $S$, summing the factor loss with weight $1/m$ over its multiplicative semigroup gives exactly
\[
 \sum_{m\ \mathrm{supported\ on}\ S}
 \frac{1}{m}\prod_{\ell\mid m}\frac{\ell-1}{\ell-2}
       =\prod_{\ell\in S}\left(1+\frac1{\ell-2}\right).             \tag{4}
\]
The Euler product over $[X^\alpha,2X]$ is $O_\alpha(1)$ by Mertens' estimate. The Euler product over the heavy primes up to $2X$ is at most
\[
 C\exp(H_B(2X))\quad\text{and}\quad C\frac{\log(2X)}{\log R},
\]
using $\log(1+1/(\ell-2))=1/\ell+O(1/\ell^2)$. The latter bound includes all primes in $[R,2X]$. Overlap between the two allowed sets only enlarges the majorant when the products are multiplied. Multiplying (3) by $4/(2^h m X)$, summing $h\ge1$, and using (4) shows that the log cost in this dyadic range is
\[
 \ll_B\frac{\min\!\left(e^{H_B(2X)},\log(2X)/\log R\right)}
                 {(\log X)^2}.                                    \tag{5}
\]

## Summing across dyadic ranges

Use $H_B(2X)\le H_B$ and write $X=2^jR$. Splitting $\log X$ at $e^{H_B}\log R$, or integrating the two monotone pieces of (5), gives the upper bound $O_B((1+H_B)/\log R)$ for the total surviving log cost. Since this cost stays bounded below, $H_B\gg_B\log R$. Choose $c_B>0$ small enough that the whole prime harmonic sum in $[R,\exp(R^{c_B})]$ is less than $H_B-1$, by Mertens' estimate. Above this interval at least one unit of harmonic mass remains, requiring at least $\exp(R^{c_B})$ distinct heavy bases. This proves (1).

For (2), denote the supremum on the left by $A$. Instead of splitting at $e^{H_B}\log R$, bound (5) above using $e^{H_B(2X)}\le e^A(\log(2X)/\log R)^{1-\eta}$. The sum is $O_B(e^A/(\eta\log R))$, uniformly for $0<\eta\le1$. Positivity of the missing mass proves the claimed lower bound on $A$. For the stated choice of $\eta$, Mertens also gives $H_B(2X)\le\log(\log(2X)/\log R)+O(1)$, so an interval approaching the lower bound has prime harmonic mass tending to infinity and heavy fraction tending to one.
