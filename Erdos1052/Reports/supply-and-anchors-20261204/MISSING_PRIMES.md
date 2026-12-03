# Missing small primes force many anchors

For a unitary perfect number other than $6,60,90,87360$, let $m$ count the odd anchors in the sense of [the run decomposition](NETWORKS.md). The following bounds are unrestricted in size and odd multiplicities.

| Primes absent from $N$ | Lower bound on $m$ |
|---|---:|
| $3$ | 75 |
| $5$ | 6 |
| $7$ | 4 |
| $3,5$ | 1014 |
| $3,7$ | 1842 |
| $5,7$ | 15 |
| $3,5,7$ | 3548 |

In particular any still-unknown five-anchor solution must be divisible by 15. All solutions with at most 74 anchors are divisible by 3, including the four small exceptions by direct inspection.

Write $S$ for the missing primes. For a root $b\notin S$, let $t_0$ be the first positive exponent satisfying the anchor definition and $b^{t_0}\not\equiv-1\pmod r$ for all $r\in S$. This search terminates, since a positive even multiple of all $r-1$ works. Every actual exponent $t$ at $b$ satisfies $t\ge t_0$: every factor of $b^t+1$ divides $2N$. Let $l$ index the longest initial run $b,2b-1,\ldots,1+2^l(b-1)$ of primes excluding $S$. The run length is finite, since $1+2^{b-1}(b-1)$ is a composite multiple of $b$. Positivity of the factors and monotonicity with the exponent prove the upper bound
$$ F_b\le W_b=(1+b^{-t_0})\frac{2^l b}{1+2^l(b-1)}. $$
Disjointness need only be imposed at the distinct roots to get an upper bound on any product of $m$ run factors.

For $B=20000$, every unexamined root $b>B$ has $F_b<(B+1)/(B-1)=\lambda$. List all roots $b\le B$ satisfying $W_b>\lambda$, sorted by decreasing $W_b$, and extend the list with as many copies of $\lambda$ as required. The first $m$ terms have product at least the odd abundancy of every admissible $m$-anchor solution. Independently of $S$, the published small-binary-exponent classification gives $a\ge11$ for every solution considered, whence the odd abundancy is at least $4096/2049$. The first index whose product reaches this target gives the table. All comparisons in the [standard-Python certificate](verify_missing_primes.py) use exact rational arithmetic. For example, with $3,5$ absent only 451 individual weights exceed the tail bound, and the 1013-factor bound still falls short. The stated thresholds need not be optimal. [Subbarao, Cook, Newberry and Weber, Theorems 1–2](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf#page=3)
