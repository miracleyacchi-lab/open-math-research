# A uniform loss when the binary source supplies powers of five

Expand the source $2^a+1$ alone, reserving the primes 2 and 5 and expanding each other distinct prime once. Let $H=\sum v_2(p+1)$ over this closure, and let $X=v_5(2^a+1)+\sum v_5(p+1)$ be its entire five-adic transfer. Let $D=\prod p^{c_p-1}$ use all incoming ordinary multiplicities, $F=\prod(1+1/p)$, and put $G=1+H+\log D$. All logarithms below are natural. There is no assumption of exact perfection, source disjointness, or a bound on any factor.

For all sufficiently large $a$, with an absolute positive constant,
$$
                  a\log 2-X\log5\gg\frac{\log a}{\log\log a}.
$$
If at most $k$ of the five-adic contributions are positive, including the direct source contribution, the stronger bound for each fixed $k$ is
$$
                  a\log 2-X\log5\gg_k a/(\log(2a))^k.
$$
If at most $s$ **different positive values** occur among the contributions, with their multiplicities unrestricted, then
$$
       1+a\log 2-X\log5\gg_s a^{1/(s+1)}/(\log(2a))^{s/(s+1)}.
$$
This is a bound on five-adic transfer from the binary source; the older $81w$ estimate concerns runs ending at a divisor of the five-source. The number $X$ can be arbitrarily large.

**Truncation and the logarithm estimate.** Choose one incoming occurrence for each ordinary prime and freeze the surplus occurrences as their actual prime values, distributed over the rows, with product $D$. The retained expressions form a forest. An ordinary row is $p=2^{h_p}5^{w_p}E_p\prod_{\rm children}q-1$ and the source row is $2^a+1=5^{b_0}E_0\prod_{\rm roots}p$, with $b_0=v_5(2^a+1)$. For a positive value $m$ among the $w_p,b_0$, replace every $5^w$ with $w\ge m$ by zero, also in the source row if appropriate. Call the resulting integer $K$. Then
$$
 K\equiv2^a+1\pmod {5^m},\qquad
 \log(2+|K|)\ll G+\sum_{0<w<m}w.
$$
The sum counts multiplicities. To verify the height bound, majorize a truncated ordinary row by $2\cdot2^{h_p}E_p 5^{w_p\mathbf1_{w_p<m}}$ times the child majorants. All are at least one; the extra factor 2 covers subtraction of one even for negative evaluated children. A cut row is $-1$. Multiply these bounds up to the source; there are at most $H$ ordinary rows, $\prod E_p E_0=D$, and each retained charge occurs only once. The argument also works when $K=0$.

Write $C=K-1$. It is a nonzero 5-unit because $C\equiv 2^a\pmod {5^m}$. Every charge $m$ is $O(a)$ because the source bounds every label. If $|C|\ge2^a$, then $m\ll\log(2+|C|)$. Otherwise $2^a/C-1$ is nonzero. Yu's quantitative two-logarithm bound over the rationals at the fixed prime 5, with units 2 and $1/C$ and exponents $a,1$, gives
$$
 m\le v_5(2^a-C)\ll \log(2a)\bigl(1+\log(2+|C|)\bigr).
$$
In the cases $C=\pm1$ the same bound follows from the orders of 2 modulo 5 and LTE. A signed power of two can likewise be reduced by LTE. This is a quantitative valuation estimate, independent of the signs of truncated coefficients. [Gherga and Siksek, Theorem 5.4 and equation (24), giving Yu's theorem](https://msp.org/ant/2025/19-4/ant-v19-n4-p02-s.pdf)

**Summing the gaps.** For an absolute $Q=C_0\log(2a)\ge1$, every occurring $m$ is at most $Q(G+\sum_{w<m}w)$. Order the $k$ positive charges, with multiplicity. Each charge increases $G+$ processed sum by a factor at most $1+Q$. Therefore $G+X\le G(1+Q)^k$. More precisely, if the positive levels have multiplicities $n_1,\ldots,n_s$, then
$$
                 G+X\le G\prod_{i=1}^s(1+n_iQ).
$$
The empty lists cause no exception. Also the exact source normalization reads
$$
                 2^H5^XD=(2^a+1)F.
$$
Since $1\le F\le(4/3)^H$, the quantity $1+a\log2-X\log5$ lies between absolute positive constant multiples of $G$. In the lower direction use $H\log(3/2)+\log D+1-\log(1+2^{-a})$; in the upper direction use $H\log2+\log D+1$. Also $a\ll G+X$ and $k\le H+1\le G$. Taking logs in $a\ll G(1+Q)^k$ gives $G\gg\log a/\log\log a$ as $a\to\infty$. Keeping $k$ fixed gives the second bound; bounding $n_i\le k\le G$ in the grouped product gives the third.

**Connection to H2.** For any numerical pair with $B_5\ge e$, the five-source deficit $d(e)$ satisfies $d(e)\le X$. Consequently
$$a\log2-d(e)\log5\gg\log a/\log\log a.$$
Together with $e<8d(e)5^{d(e)}$ from [the earlier self-deficit theorem](../supply-and-anchors-20261204/EVEN_SUPPLY.md), this gives $e\ll a2^a\exp(-c\log a/\log\log a)$ for all large $a$ satisfying the five-budget test. For an actual solution the sources are disjoint, $D=1$ and $X=d(e)$; its binary source must spend $H\gg \log a/\log\log a$ binary units on itself. This necessary lower bound for $H$ does not give the total binary deficit. Families in which both sources grow, each spreading its transfer over many levels, are still possible under these estimates.

[Exact finite replay](verify_cross_transfer.py) checks normalization, signed truncation and an integer height majorant on 195 certified binary inputs, with 850 cut-level checks over two selections of parents. The binary tree at 1122 alone has 163 ordinary labels, 222 surplus incoming occurrences, four distinct positive charge levels, and supplies 49 units at 5 and 304 at 2. The joint totals with exponent 43 are 57 and 320, respectively. The five known unitary-perfect controls are included. [Replay output](CROSS_TRANSFER_LOG.txt)
