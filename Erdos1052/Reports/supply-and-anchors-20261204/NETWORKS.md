# Three-anchor classification and exact supply networks

**Theorem.** The unitary perfect numbers with at most three odd anchors are exactly
$$6,\quad 60,\quad 90,\quad 87360.$$
In particular none has exactly three anchors. This conclusion allows arbitrary odd multiplicities and arbitrarily large binary exponent. Two different finite certificates are given below.

## Definitions and a small cutoff

Write $N=2^a\prod_{p\text{ odd}}p^{e_p}$. Unitary perfect means $\prod_{p\mid N}(1+p^{e_p})=2N$. An odd base $b$ is an anchor if $e_b>1$ or $(b+1)/2$ is not an odd prime. From each remaining base $p$ the odd prime $q=(p+1)/2<p$ must divide $N$. Since $p=2q-1$ is the only inverse step, the odd support partitions into disjoint runs starting at anchors. A run with root $b$, root exponent $t$ and $l$ additional vertices has prime labels $x_j=1+2^j(b-1)$, $0\le j\le l$. Its contribution to abundancy is
$$ F_b=(1+b^{-t})2^l b/x_l < (b+1)/(b-1). $$
This follows from $x_j+1=2x_{j-1}$. An anchor may stop a run even if the next label is a prime. [Run decomposition and two-anchor bound](../global-budget-20261204/ANCHORS.md)

Any two disjoint runs have product at most $128/65$. Indeed runs starting at 3, 5 and 7 have respective maxima $8/5,6/5,16/13$, by stopping before the composites 9 or 25. Every start $b\ge11$ gives $F_b<6/5$. Distinct starts 3 and 5 force the 3-run to stop before 5. The maximum comes from $3,5$ on one run and $7,13$ on the other, all with exponent 1.

For $a\le6$ the unconditional published classification gives $6,90$ for $a=1$, $60$ for $a=2$, none for $a=3,4,5$, and $87360$ for $a=6$. Theorem 1 states these as assertions about any unitary perfect $N$. [Subbarao and Warren, *Unitary perfect numbers*, 1966](https://doi.org/10.4153/CMB-1966-018-4), [Subbarao, Cook, Newberry and Weber, *On unitary perfect numbers*, Theorem 1(2),(3),(5),(7)](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf#page=3)

Suppose $a\ge7$. The odd product is at least $256/129>128/65$. Exactly three runs are needed. If $c$ is their largest root, removing its run leaves at most $128/65$. Hence
$$ (c+1)/(c-1) > (256/129)/(128/65)=130/129,\qquad c<259. $$
All roots are odd primes at most 257. Directly following $p\mapsto2p-1$ from each such prime until the first composite gives largest label 457, from 229. The following first certificate only needs the root bound.

## Certificate 1. Exact enumeration of two unknown exponents

The 3-run must be exactly $3,5$, both to the first power. If 3 is absent, each of the at most three runs is bounded by $6/5$ except possibly the 7-run, bounded by $16/13$. If 3 is present but its run lacks 5, or its own exponent is at least two, that run contributes at most $4/3$, using $(1+1/9)(1+1/5)=4/3$ in the latter case. Among the other two runs at most one is rooted at 7, so their product is at most $(16/13)(6/5)$. The resulting total is at most $128/65$.

For the other two distinct roots $7\le b<c<259$, enumerate each possible nonempty prefix of the prime sequence $p,2p-1,\ldots$ and discard intersecting pairs. Let their numbers of extra vertices be $l_b,l_c$. The root exponents $t,u$ remain arbitrary. Every extra vertex costs exactly one dyadic unit. For an odd base define
$$ h(b,t)=v_2(b^t+1)=\begin{cases}1&t\text{ even},\\v_2(b+1)&t\text{ odd}.\end{cases} $$
The parity of $t,u$ determines the exact binary exponent
$$ a=2+l_b+l_c+h(b,t)+h(c,u) $$
because 3 and 5 supply three dyadic units and the target valuation is $a+1$. Write
$$ C=(1+2^{-a})(8/5)\,(2^{l_b}b/x_{l_b})\,(2^{l_c}c/y_{l_c}). $$
We require $C(1+b^{-t})(1+c^{-u})=2$. Discard $C\ge2$ and $a<7$. Choose which of the two primary powers is smaller, writing $X=p^v\le Y=q^w$. Then $C(1+1/X)^2\ge2$ gives a terminating bound on $v$. For each $v$ of the selected parity, $1/Y=2/[C(1+1/X)]-1$ determines the other primary power. Check its sign, numerator, prime base, exponent parity, ordering, and anchor condition. Every comparison uses integers or exact rational numbers.

[verify_three_runs.py](verify_three_runs.py) executes this entire certificate with standard Python. It visits 2052 disjoint prefix pairs with $b<c$, retains 1944 prefix/parity choices with $a\ge7$ and $C<2$, and tests 176 smaller primary powers after the parity and anchor conditions. None completes the equation. This proves the theorem. No assumption on factorization or a search-height cutoff enters this certificate.

## Certificate 2. All exact networks with bounded prime support

For any bound $B$ on the prime bases, [verify_networks.py](verify_networks.py) independently enumerates every actual unitary perfect number with at most the specified anchor count. The search places no separate bound on $N$, $a$, or any odd exponent.

If $p^t\Vert N$ and $t>1$, a primitive prime divisor $q$ of $p^{2t}-1$ has $\operatorname{ord}_q(p)=2t$. Thus $q\mid p^t+1$ and $q\mid N$. The only exception with $t>1$ is $p=2,t=3$. Consequently every possible exponent appears among 1, the binary exception 3, and the half-orders of $p$ modulo the odd primes $q\le B$. This applies to $p=2$ as well. [Bang–Zsigmondy theorem, statement and exceptions](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0998-3.pdf#page=2)

For each such candidate $t$, $q$ divides $p^t+1$ exactly when $\operatorname{ord}_q(p)=2d$ and $t/d$ is an odd integer. In that case $v_q(p^t+1)=v_q(p^d+1)+v_q(t/d)$. The first valuation is found by exact modular exponentiation. Multiplying the determined prime powers, including the explicit dyadic valuation, gives the full $B$-smooth part. Equality of that integer to $p^t+1$ certifies smoothness. Primes and the factorizations of small integers $q-1$ are obtained by trial division. The program never requires an oracle to factor a large integer.

To see why search from the binary vertex suffices, orient an edge from the block $p^{e_p}$ to every prime divisor of $p^{e_p}+1$. Let $S$ comprise the vertices unreachable from 2 in a solution. There is no incoming edge from outside $S$. Exact primewise balance gives $\prod_{p\in S}p^{e_p}\mid\prod_{p\in S}(p^{e_p}+1)$. If nonempty, its quotient is an integer strictly between 1 and 2, since the factors are a proper nonempty subproduct of the full abundancy 2. Thus $S$ is empty. In the depth-first search the next vertex is the largest already demanded unassigned prime. Assigned edges are accumulated with full valuation, and a branch ends if any assigned demand exceeds its target ($e_p$ at odd $p$, $a+1$ at 2). Reaching a closed support with all these equalities is sufficient. The script independently recomputes the defining integer identity for each solution.

### Enumeration results

Run from this directory with standard Python 3.

```sh
python verify_three_runs.py
python verify_networks.py --limit 457 --anchors 3
python verify_networks.py --limit 20000 --anchors 7
```

For $B=457$ and at most three anchors, the admissible binary exponents from binary-block smoothness alone are $1,2,3,4,5,6,7,8,9,10,12,14,15,18$. The only solutions are the four in the theorem. Combined with the unconditional reduction above, this is the second certificate.

For $B=20000$, the admissible binary exponents are $1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,18,21,22,24,25,26,30,42$. The following state counts are recorded on entry, before pruning on the current number of assigned anchors or capacity. A partially assigned state at $m=0$ can include ordinary singleton blocks. Entries at $m=8$ are pruned immediately. At $m\le7$ the column on the right counts actual solutions, each reached once; in these runs every closed state surviving the capacity test happened to give equality.

| Assigned anchors $m$ | Entries for $B=457$, cutoff 3 | Entries for $B=20000$, cutoff 7 | Actual solutions for $B=20000$ |
|---:|---:|---:|---|
| 0 | 16 | 28 | 0 |
| 1 | 89 | 182 | $6,60,90$ |
| 2 | 254 | 723 | $87360$ |
| 3 | 531 | 2059 | 0 |
| 4 | 856 | 5319 | 0 |
| 5 | — | 12810 | 0 |
| 6 | — | 30200 | 0 |
| 7 | — | 70338 | $146361946186458562560000$ |
| 8 | — | 142175 | — |

Wall's number has seven anchor runs: $(3)$, $(5^4)$, $(7,13)$, $(11)$, $(19,37)$, $(79,157,313)$, $(109)$. This is a check of the full multiplicity and chain conventions. The enumeration in this table is bounded by greatest prime factor 20000. The large-prime cases at [four anchors](FOUR_NETWORKS.md) and [five anchors](FIVE_BINARY.md) are treated separately. The entries at six and seven anchors remain bounded results. [Wall, *The fifth unitary perfect number*](https://doi.org/10.4153/CMB-1975-021-9)
