# The reciprocal density of primes with large exponents and the global abundancy tail

Let $N$ be any unitary perfect number, $a=v_2(N)$, and $e_p=v_p(N)$. The primary factors are the individual $p^{e_p}$ with $e_p>0$. This note does not assume that a particular odd prime divides $N$, that an odd exponent is bounded, or that only finitely many odd primes may have repeated powers.

Fix $B\ge0,D\ge1$. Call an odd prime large-exponent for $N$ if $e_\ell>D\ell^B$, and put
$$
 T_N=\{\ell\text{ odd prime}:e_\ell>D\ell^B\},\qquad
 H_N(t)=\sum_{\ell\le t,\ \ell\in T_N}\frac{1}{\ell}.
$$

**Uniform tail.** Suppose, for fixed $A\ge0$ and $0<\eta\le1$, that
$$
 H_N(t)\le A+(1-\eta)\log\log(3t)\qquad(t\ge2). \tag{1}
$$
Then for $Y\ge3$,
$$
 \sum_{\substack{p\text{ odd},\ e_p>0\\p^{e_p}>Y}} \log(1+p^{-e_p})
 \ll_{A,B,D,\eta} (\log Y)^{-\eta}. \tag{2}
$$
In particular a uniform bound on $\sum_{\ell\in T_N}1/\ell$ suffices for $O(1/\log Y)$, even when the sets $T_N$ and their cardinalities vary without bound. The estimate gives a finite-support versus large-exponent-density alternative below.

## Charging uses of small primes exactly

Choose $K>\max(16,B+1)$ and consider singletons $p$ with $e_p=1$, $p>Y$. If $p+1$ has an odd prime divisor $\ell\notin T_N$ with $\ell\le p^{1/K}$, charge $p$ to one such $\ell$. At most $e_\ell$ distinct $p$ can be charged to each $\ell$, since the product of the corresponding $p+1$ factors divides $\sigma^*(N)=2N$. Every one of these $p$ satisfies $p\ge\max(Y,\ell^K)$. Thus their total reciprocal contribution is at most
$$
 \sum_{\ell\notin T_N,\,\ell\text{ odd prime}}
       \frac{e_\ell}{\max(Y,\ell^K)}
 \ll_{B,K} D Y^{(B+1)/K-1}. \tag{3}
$$
For the bound, majorize by the sum over integers and split at $Y^{1/K}$. The same charging argument works for bases with any odd exponent, since $p+1$ divides $p^{e_p}+1$ in that case.

For every remaining singleton in $x\le p<2x$, where $x\ge Y$, and every odd prime $\ell\le z=x^{1/K}$, its residue avoids $0\pmod\ell$; it also avoids $-1\pmod\ell$ unless $\ell\in T_N$. We next bound the number of integers surviving exactly these residue tests. Neither primality of the survivors nor a distribution hypothesis about $T_N$ is needed for this upper bound.

## The upper-bound sieve with varying sets of omitted residues

Set $\nu(\ell)=2$ at the odd primes $\ell\le z$ outside $T_N$, $\nu(\ell)=1$ for those inside $T_N$, and $\nu=0$ elsewhere. The standard large sieve for omitted residue classes gives, up to an absolute constant, at most
$$
 \frac{x+L^2}{G(L)},\qquad
 G(L)=\sum_{\substack{d\le L\\d\text{ squarefree}}}
        \prod_{\ell\mid d}\frac{\nu(\ell)}{\ell-\nu(\ell)} .
$$
A precise version for an interval is given in Lemma 1 of the cited paper. [Large sieve inequality for omitted classes](https://math.colgate.edu/~integers/u91/u91.pdf#page=5)

Take $L=\lfloor\sqrt{x}\rfloor$. To see uniformity in $T_N$, choose a squarefree divisor of $\prod_{\ell\le z}\ell$ by including each prime independently with probability $\nu(\ell)/\ell$. Its probability mass is proportional to the summand in $G$. Its expected logarithm is
$$
 \sum_{\ell\le z}\frac{\nu(\ell)\log\ell}{\ell}
 \le 2\log z+O(1)
$$
by the first Mertens estimate. By Markov's inequality, for sufficiently large $x$ at least half the mass is on $d\le L$. Consequently $G(L)\ge\tfrac12\prod_{\ell\le z}(1-\nu(\ell)/\ell)^{-1}$. The finitely many smaller $x$ are absorbed in the constant. The Mertens product estimate and $\log((\ell-1)/(\ell-2))=1/\ell+O(1/\ell^2)$ for odd primes give
$$
 \#\{\text{survivors in }[x,2x)\}
 \ll_K \frac{x\exp H_N(x^{1/K})}{(\log x)^2}. \tag{4}
$$
The exclusion of $\ell=2$ is essential: both residues modulo two must never be forbidden. For Mertens' prime estimates see [Mertens' theorems, MIT analytic number theory](https://math.mit.edu/classes/18.785/2016fa/ProblemSet9.pdf#page=2).

Under (1) the right side of (4) is $O_{A,K}(x/(\log x)^{1+\eta})$. Divide by $x$ and sum over $x=2^jY$, $j\ge0$, to obtain $O_{A,K,\eta}((\log Y)^{-\eta})$ for the reciprocal sum of uncharged singletons. For nonsingleton primary factors $p^{e_p}>Y$, the bases $p\le\sqrt Y$ contribute $\le\sqrt Y/Y$ and the bases $p>\sqrt Y$ contribute $\le\sum_{m>\sqrt Y}m^{-2}\ll Y^{-1/2}$. Combining these bounds with (3) and $\log(1+u)\le u$ proves (2).

There is also a direct version for any chosen exceptional set $T$ of odd primes, with arbitrary capacities outside it: the singleton tail is at most
$$
 \sum_{\ell\notin T,\ \ell\text{ odd prime}}\frac{e_\ell}{\max(Y,\ell^K)}
 + C_K\sum_{j\ge0}
 \frac{\exp(H_T((2^jY)^{1/K}))}{(\log(2^jY))^2}.
$$
In particular taking $T$ empty gives a capacity-weighted bound for each individual solution. Taking $T=T_N$ and using (1) yields the uniform form above.

## A finite-budget inequality at the binary-exponent scale

For a single solution, set $Z=\max(Y,(a+1)^2)$ and let
$F_Y=\prod_{p\text{ odd},\ 0<e_p,\ p^{e_p}\le Y}(1+p^{-e_p})$.
The total number of odd prime factors of $N$ is at most $a+1$: each odd component contributes at least one unit to $v_2(\sigma^*(N))=a+1$. Hence singletons above $Z$ contribute at most $(a+1)/Z$, without any sieve. Applying (4) only to the dyadic blocks starting at $x\le Z$, and using (3) and the square-power bound, yields
$$
 \log\frac{2}{(1+2^{-a})F_Y}
 \le C_{B,K}\left(
  \frac{\exp H_N(Z^{1/K})}{\log Y}
  +D Y^{(B+1)/K-1}+Y^{-1/2}
 \right)+\frac{a+1}{Z}. \tag{5}
$$
Every prime counted in $H_N$ on the right is at most $Z^{1/K}$. For example, if the left side stays above a fixed $c>0$ while $Y,a\to\infty$, then $H_N(Z^{1/K})\ge\log\log Y-O_{c,B,D,K}(1)$. This is a necessary condition on actual odd exponents of *the same solution*, with an explicit prime cutoff.

## Forced bounded primary factors

Under (1), for every integer $j\ge1$ there are thresholds $Q_j,A_j$ depending only on $j,A,B,D,\eta$, such that every such $N$ with $a\ge A_j$ has **at least $j$ distinct odd primary factors $p^{e_p}\le Q_j$**.

Here is a recursion. Choose an upper bound $E(Y)$ from (2) tending to zero. Having secured $j-1$ smallest primary factors $b_i\le Q_i$, set $R=\prod_{i<j}Q_i$, with empty product one. For their product of local abundancies $F=\prod_{i<j}(1+1/b_i)$, exactness and the positive binary factor imply $F<2$. Its denominator divides $\prod b_i$, whence $2-F\ge1/R$ and $\log(2/F)\ge1/(2R)$. Take $Q_j>Q_{j-1}$ with $E(Q_j)<1/(4R)$ and $A_j\ge A_{j-1}$ with $2^{-A_j}<1/(4R)$. If every remaining odd primary factor exceeded $Q_j$, then
$$
 \log(2/F)\le \log(1+2^{-a})+E(Q_j)<1/(2R),
$$
a contradiction. This also covers the case of no remaining factors.

In particular, on any such sequence with $a\to\infty$ one can successively pass to subsequences on which the first $j$ odd primary factors are constant. A diagonal subsequence has infinitely many **fixed** primary factors. Their infinite product of local abundancies is exactly 2: each finite partial product is bounded by 2, and (2) bounds the error from truncating all prime powers above a chosen height. This is stronger than requiring the number of distinct prime factors to go to infinity. Here the size of each of the first $j$ primary factors is bounded independently of $N$.

## Unconditional alternative for divergent families

Equivalently, consider any sequence with $a\to\infty$ on which the odd prime valuations have diagonal limits in $\{0,1,2,\ldots,\infty\}$, and only finitely many primes have a finite positive limiting valuation. Then for **every** fixed $B,D$ and $0<\eta\le1$,
$$
 \sup_{t\ge2}\bigl(H_{N}(t)-(1-\eta)\log\log(3t)\bigr)
 \ \longrightarrow\ +\infty \quad\text{along the sequence}.
$$
Otherwise (1) would hold with uniform $A$ on a subsequence, yielding more globally bounded odd primary factors than the number of finite positive limiting valuations. In particular, along a subsequence one can choose $t\to\infty$ where the large-exponent primes have reciprocal sum $(1-o(1))\log\log t$; use $\eta\downarrow0$ diagonally and the usual Mertens upper bound for all primes. The two possibilities left open are an infinite stable prime-power support, or unrestricted families that supply the required harmonic mass of large odd exponents. Neither has been excluded.

For comparison, fixed-rank finiteness and explicit upper estimates on the **number** of unitary multiperfect numbers with a bounded number of distinct prime factors are already known. The present hypothesis instead allows unbounded rank and arbitrarily large exponents on a varying sparse set. [*On Unitary k-perfect Numbers*, Theorem 2](https://ccj.pku.edu.cn/Article/DownLoad?id=180787080&type=ArticleFile#page=2)

## Counting without a hypothesis on the exponents

Write $P_*(X)=\#\{N\le X:\sigma^*(N)=2N\}$. For $X\to\infty$,
$$
 P_*(X)\le\exp\left((\log 2+o(1))\frac{\log X}{\log\log X}\right).
 \tag{6}
$$
This part is a direct adaptation of the classical Wirsing reconstruction. Its denominator rule for the ordinary divisor sum is described by Pollack; the argument below verifies the rule for the unitary sum and tracks the leading constant in this elementary upper bound. We make no priority claim. [Pollack's account of Wirsing's argument, p. 2](https://www.pollack-math.net/gcdnsigmasequel.pdf#page=2).

Every solution is even (an odd $N>1$ with at least two distinct prime bases would have $4\mid\sigma^*(N)$, while a single odd prime power has abundancy $<2$). Start with $d=2^a$. At each stage $d$ is a product of complete primary factors of the solution. If $d=N$, stop. Otherwise $1<\sigma^*(d)/d<2$ since the omitted primary factors all have local abundancy greater than one. Thus $\sigma^*(d)$ cannot divide $2d$, for the quotient would be an integer strictly between one and two. Let $p$ be the least prime factor of
$$
                         \sigma^*(d)/\gcd(\sigma^*(d),2d).
$$
Since $\sigma^*(d)\mid2N$, this $p$ divides $N/d$ and is new. The next divisor is $dp^{e_p}$. Equality $\sigma^*(d)=2d$ recognizes the end from $d$ alone. Consequently $a$ and the sequence of exponents encountered in this deterministic process identify $N$ uniquely.

For (6), take $y=\log X/(\log\log X)^3$ for sufficiently large $X$. Record all $e_p$, including zero, for primes $p\le y$. This includes $a$ and allows at most $(1+\lfloor\log_2 X\rfloor)^{\lfloor y\rfloor}$ assignments, whose logarithm is $o(\log X/\log\log X)$. For $p>y$ record the positive exponents in traversal order. Their sum is $\le K=\lfloor\log X/\log y\rfloor$, so there are at most $2^K$ possible strings (compositions of all integers up to $K$, including the empty string). The two records suffice for reconstruction since the next prime determines which record to consult. As $\log y\sim\log\log X$, this proves (6).

If at most $R$ odd primes occur to exponent $>1$, with $R$ fixed, then the number of such $N\le X$ is
$$
                           O_R((1+\log X)^{2R+1}).
$$
Record $a$ and at most $R$ ordered pairs. Each pair specifies the number of singleton steps since the preceding exceptional step and the next repeated prime's exponent. After the final pair, use exponent one until the detectable equality. All recorded integers are at most $\log_2 X$. These counting bounds still permit infinitely many unitary perfect numbers.
