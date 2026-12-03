# Explicit binary exponent bounds at five, six and seven anchors

## Five anchors

Let $F_b$ be the contribution to the odd abundancy of the path rooted at $b$, including its full primary block and $L$ singleton extensions. Its vertices are $b_j=1+2^j(b-1)$ for $0\le j\le L$ and $F_b<(b+1)/(b-1)$. Set $T_a=2/(1+2^{-a})$. For any unitary perfect number with five anchors the exact odd abundancy is $T_a$. To obtain a ceiling on $a$ it suffices to consider $a\ge26$. Sort the bases increasingly. Let $M_j$ be the following upper bounds for the first $j$ factors, whose product is strictly less than 2:
$$
(M_0,M_1,M_2,M_3,M_4)=(1,8/5,128/65,25088/12545,314804224/157402115).
$$
These follow from the [original two-anchor bound](../global-budget-20261204/ANCHORS.md), the [three-run gap](FOUR_ANCHOR_GAP.md), and the [four-run gap](FIVE_ANCHOR_GAP.md). From
$$T_{26}<M_j\left((b_{j+1}+1)/(b_{j+1}-1)\right)^{5-j}$$
the sorted bases are bounded by 14, 35, 386, 50187, 480965379, respectively. All comparisons are integer comparisons.

For a prime $r$ with 2 primitive modulo $r$ and $b>r$, any path with $L\ge r-2$ has $r\mid b-1$. Otherwise the residues $2^j$ for $0\le j\le r-2$ include $-1/(b-1)$ and $b_j$ is composite. The eight primes $3,5,11,13,19,29,37,53$ each have primitive element 2, and their product is 2317696095. Consequently $b>53$ in the displayed range implies $L\le50$. A small base is checked directly.

Put $h=v_2(b+1)$. Every such ray has dyadic cost at most $h+L$, since an odd anchor exponent costs $h$ and an even one costs 1. For each possible $h$ and threshold $v$, candidates with $h+L\ge v$ obey both $b\equiv-1\pmod {2^h}$ and $b\equiv1$ modulo the product of the verified primitive-root primes up to $v-h+2$. The [certificate](verify_five_dyadic.py) enumerates these arithmetic progressions and discards each candidate extension only upon exhibiting a proper divisor. It permits composite bases and extensions when trial division has no witness. This only enlarges the upper bounds. The respective costs are at most $4,6,7,14,24$. Therefore $a+1\le55$. For an actual five-anchor candidate the [singleton reduction](FIVE_REDUCTION.md) gives $3,5$ in the first run and $7$ in the next run, and locks 3's unique incoming occurrence. Any other root $b\equiv2\pmod3$ must then have even exponent. Substituting these facts gives the stronger cost bounds $3,4,7,14,23$ and $a\le50$ even. The [final classification](FIVE_BINARY.md) eliminates all these possibilities.

## Six and seven anchors

The following conservative ceilings require only certified primitive roots at a finite set of primes:
$$m=6\implies a\le19644,\qquad m=7\implies a\le3668030.$$
The proof gives bounds on *all* odd exponents via the previous fixed-$a$ enumeration argument if desired. It makes no squarefreeness assumption on the odd part of the number.

Let $K_j$ be such that $F<2$ for a product of $j$ disjoint admissible odd paths implies $2-F\ge2^{-K_j}$. Initialize $0\le j\le4$ by the ceilings of $\log_2(1/(2-M_j))$. All the $K_j$ used below are nondecreasing. For a subcritical product of $r$ paths exceeding $2-2^{-K_{r-1}-1}$, its sorted root $b_{j+1}$ satisfies
$$
\frac{2(r-j)}{b_{j+1}-1} >
\log\frac{2-2^{-K_{r-1}-1}}{2-2^{-K_j}}\ge 2^{-K_j}/4 .
$$
Here one may replace the first strict sign by a weak one. The last comparison follows by integrating $1/t\ge1/2$ across the interval. Thus $b_{j+1}<2^{n_j}$ with $n_j=K_j+\operatorname{bitlength}(8(r-j))$. If $a\ge K_{r-1}+2$ then $T_a$ belongs to this near-2 interval, so the same root bounds apply to exact solutions.

For a root $b<2^{n_j}$, list primes at which 2 is primitive until the sum of their $\lfloor\log_2 p\rfloor$ is at least $n_j$. Let $p_*$ be the largest prime used. The previous congruence proof yields $L\le p_*-2$. In the case $b\le p_*$, Fermat's theorem rules out $b_{b-1}$ and gives $L\le b-2$ directly. No density theorem concerning primitive roots is invoked. A ray has dyadic cost at most $n_j+L$, and its last label is less than $2^{n_j+L}$. Write $H$ for the sum of these upper exponents across the $r$ paths. Exactness yields $a\le\max(K_{r-1}+1,H-1)$.

To iterate, remove from the abundancy the $r$ factors $1+1/b^t$ at the anchors. The rational geometric factor left is $\prod 2^L b/b_L$ with denominator at most $2^H$. Reinsert the removed factors in order of increasing denominators $n=b^t$. Suppose the current product has an unreduced denominator $D$, hence lies at most at $2-1/D$. If the next $n\ge8rD$, the remaining factors multiply to at most $(1-r/n)^{-1}$ by the product lower bound for their inverses. This leaves a gap at least $1/(2D)$. Otherwise the next unreduced denominator is at most $8rD^2$. At the last step an unreduced denominator still gives a gap by integrality. Hence we may use
$$K_r=2^rH+(2^r-1)\operatorname{bitlength}(8r)+1.$$
Products initially at most $2-2^{-K_{r-1}-1}$ already have the claimed gap. The [finite certificate](verify_rank_bounds.py) gives $K_5=6619$, $K_6=1257659$. For every modular primitive-root test it factors $p-1$ by a sieve of least prime factors and checks $2^{(p-1)/q}\not\equiv1\pmod p$ for each prime $q\mid p-1$. The last primitive-root prime needed for $m=7$ is 2390723. These wide explicit bounds do not classify six- or seven-anchor solutions.
