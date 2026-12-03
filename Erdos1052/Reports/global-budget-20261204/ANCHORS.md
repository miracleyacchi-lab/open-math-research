# A finiteness criterion with unrestricted odd multiplicities

Write a unitary perfect number as $2^a\prod p^{t_p}$ with $p$ odd. Call an odd base $p$ an **anchor** if $t_p>1$ or $(p+1)/2$ is not an odd prime. The definition refers to the full prime-power block in the actual number. For every fixed $m$, the unitary perfect numbers with at most $m$ anchors form a finite, effectively enumerable set. No bound on the sizes or exponents of the anchors, on the number of other primes, or on the exponent of two is assumed. In particular the anchor count must tend to infinity along every sequence of distinct solutions. This strengthens the fixed-number-of-prime-factors criterion on the specified families; it does not bound the anchor count of all solutions.

## Exact decomposition and limit proof

Every nonanchor $p$ has exponent one and $p+1=2q$ for an odd prime $q<p$. Since $p+1\mid 2N$, $q$ is in the support. Repeated descent terminates at an anchor. From $q$ there is at most one inverse step to a nonanchor, namely $2q-1$. Thus the odd support partitions into one path per anchor. A path with anchor $b$, exponent $t$, and $l$ additional vertices consists of the prime labels $x_j=1+2^j(b-1)$ for $0\le j\le l$. Fermat's little theorem shows that $b\mid x_{b-1}$ and $x_{b-1}>b$. Hence $l<b-1$. In particular the path has at most $b-1$ vertices. Its exact contribution to abundancy telescopes to
$$
 F_b=(1+b^{-t})\prod_{j=1}^l(1+1/x_j)
     =(1+b^{-t})\frac{2^l b}{1+2^l(b-1)}
     <\frac{b+1}{b-1}.
$$
Here a run ends at its last nonanchor, even if the next integer is an anchor belonging to a different block.

Suppose there are infinitely many such solutions. For each fixed $a$, there are finitely many by the exact dyadic budget and Subbarao–Warren. Take $a\to\infty$, and a subsequence with a constant number of anchors, sorted increasingly, each either fixed or tending to infinity. A fixed anchor has only finitely many lengths, and along a further subsequence its exponent is fixed or tends to infinity. Its possible prime labels are fixed. Each escaping anchor contributes a factor tending to one by the displayed upper bound, uniformly in its length and exponent. At the limit $\prod_b F_b=2$ would be a finite product of $(1+1/n_i)$ with all $n_i\ge3$ odd. For at least two terms the numerator of the cleared identity is divisible by 4 and the right side has valuation exactly 1; zero or one term has product less than 2. This contradiction proves finiteness. [Subbarao–Warren, Corollary 1](https://doi.org/10.4153/CMB-1966-018-4)

## A computable bound on the dyadic exponent

A uniform rational gap is needed because the exponents at the currently bounded anchors are still free. Put $g_0=1$ and $g_j=\min(g_{j-1}/2,(g_{j-1}/4)^j)$ for $j\ge1$. A product $F<2$ of at most $j$ factors $1+1/n$, with odd integers $n\ge3$, has $2-F\ge g_j$. For a product of exactly $j$ sort the denominators increasingly. If the largest is at least $4/g_{j-1}$, adding its factor to the prefix increases the product by at most $g_{j-1}/2$. Otherwise the entire denominator before reduction is at most $(4/g_{j-1})^j$ and the positive rational gap is at least its reciprocal. The inductive bound also covers fewer factors.

Here is a terminating, intentionally coarse bound. Start with zero covered vertices and a bound $r_0=0$. After the first $j$ sorted anchors are known to account for at most $r_j$ labels, let $g=g_{r_j}$ and set
$$
 B_j=1+\lceil 8m/g\rceil, \qquad r_{j+1}=r_j+B_j .
$$
If $2^{-a}\ge g/8$, then $a\le\log_2(8/g)$. Otherwise, if all remaining anchors exceed $B_j$, the product of their factors is $\le\exp(2m/(B_j-1))\le\exp(g/4)$, using $\log(1+u)\le u$. The binary and all remaining factors together are at most $\exp(3g/8)$, and $(2-g)\exp(3g/8)<2$ since $\log(1-g/2)\le-g/2$. This contradicts exact abundancy. The same contradiction holds with no remaining anchor. Thus unless the displayed bound on $a$ already holds, the next anchor is at most $B_j$, with at most $B_j$ vertices on its path. Iterate at most $m$ times. In particular $a\le\lceil\log_2(8/g_{r_m})\rceil$. To enumerate after bounding $a$, there are at most $a+1$ odd bases. In an increasing list of odd primary powers, if the current product $F$ includes the binary factor and satisfies $F<2$, the next denominator $n$ satisfies $2\le F(1+1/n)^k$, where $k$ positions remain. As the right side tends to $F$, there are finitely and effectively many choices at every stage. Exact integer comparisons suffice.

## Complete classification with at most two anchors

The maximum odd-factor abundancy for at most two anchors is $128/65$, attained by the two full singleton paths $3,5$ and $7,13$. To check it, the path beginning at 3 stops by 9, so contributes at most $8/5$. The paths starting at 5 and 7 stop by 9 and 25, so contribute respectively at most $6/5$ and $16/13$. If 3 and 5 are both anchors the 3-path cannot contain 5. A path starting at $b\ge11$ contributes less than $12/10$. With neither 3 nor 5 as anchor the smaller anchor is at least 7 and the second is at least 11. These inequalities prove the maximum with the asserted equality conditions. Exact abundancy forces $a\le6$.

There is also a direct classification without an external size bound. The following exhausts $a=1,\ldots,6$.

* $a=1$. The source supplies 3 and there are at most two odd bases. If its exponent is odd, 3 uses the full dyadic budget, giving 6. If even, the odd abundancy is at most $(10/9)(6/5)=4/3$, and equality gives 90.
* $a=2$. The source requires 5 and there are at most three odd bases. Without 3 their abundance is at most $(6/5)(8/7)(12/11)<8/5$. With an odd exponent at 3 only 3 and 5 fit the budget, and equality gives 60. With an even exponent at 3 the upper bound $(10/9)(6/5)(8/7)$ is already too small.
* $a=3$. The source 9 forces at least two copies of 3. Its path contributes at most $(10/9)(6/5)=4/3$. Every possible second path contributes strictly less than $4/3$, whereas $16/9$ is required.
* $a=4$. The required $32/17$ forces anchors $3,7$ or $3,11$: with an anchor $b\ge13$ paired with 3 the bound is $(8/5)(14/12)<32/17$, and the other alternatives above are smaller. The two possible path pairs have labels in $\{3,5,7,13\}$ or $\{3,5,11\}$, excluding the obligatory prime 17.
* $a=5$. The required $64/33>(8/5)(6/5)$ forces anchors 3 and 7. Their paths cannot supply 11, which divides $2^5+1$.
* $a=6$. Equality at the maximum forces exactly $2^6\cdot3\cdot5\cdot7\cdot13=87360$.

The four solutions are therefore $6,60,90,87360$. The fifth known solution lies outside this classification. The argument was independently checked against the full multiplicity definition.

## Consequence for the two-adic budget

Let $R$ count the repeated odd bases, $D=\sum_{p\,\mathrm{odd}}(t_p-1)$, and $J$ count odd blocks with $v_2(p^{t_p}+1)\ge2$. Put $B=\sum_{p\mid N}(\Omega_{\rm odd}(p^{t_p}+1)-1)_+$, including the binary block. For an anchor of exponent one with dyadic valuation exactly one, the odd part of $p+1$ must have at least two prime factors counted with multiplicity; the alternative odd part one would give $p=1$. Thus $m\le R+J+B$. The [degree sum](GENERAL.md) gives $B=D-1+T$, where $T$ counts the singleton odd Mersenne terminals. Each such terminal uses at least two dyadic units, so $T\le J$. Therefore $m\le 2D+2J-1$. In particular **$D+J$ must tend to infinity along every sequence of distinct unitary perfect numbers**. If the total excess odd multiplicity $D$ stays bounded, a divergent sequence requires arbitrarily many odd prime powers with $v_2(p^{t_p}+1)\ge2$, and the slack $a+1-\omega_{\rm odd}(N)$ tends to infinity. This is a necessary proliferation of specific blocks. It does not force the number of odd bases to exceed the available budget.
