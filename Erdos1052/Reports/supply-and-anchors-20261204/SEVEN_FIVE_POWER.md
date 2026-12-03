# The seven-anchor classification when only five is repeated

Suppose $N=2^a5^e\prod_{p\in U}p$ is unitary perfect, where $e\ge2$ and $U$ consists of distinct odd primes different from 5. With at most seven anchors, **the only solution is Wall's number** $146361946186458562560000$, with $e=4$. This treats the two source exponents as unbounded. No congruence filters of the H2 statement are needed.

The preceding [bounded-support enumeration](NETWORKS.md) covers every case with largest odd prime at most 20000. The [missing-3 estimate](MISSING_PRIMES.md) forces the singleton 3 to occur. The $3$-run has no extension because $5$ is repeated, while the $5$-run has no extension because 9 is composite. Every other run consists of singleton primes.

## Exponents $e\ge3$

Any further solution has $a\ge11$ and a run containing a prime above 20000. Delete one such run. Its root $x$ is at least 1531, by the [first possible root calculation](FOUR_NETWORKS.md). Write $C$ for the product of the retained ordinary run abundancies, including $4/3$ at 3 and omitting the five block. Put $V=1+5^{-e_0}$ where $e=e_0$ for the fixed classes $e_0=3,4,5$, or $e\ge e_0=6$. Its exactness requires
$$ C > \frac{4096}{2049}\frac{1530}{1532V}. $$
Except for 3 there are at most four retained ordinary runs. A run at $b>1000$ has factor less than $1001/999$. Evaluate the three largest individual singleton-run factors rooted at primes from 7 to 1000. Their product times $(4/3)(1001/999)$ is strictly below the last lower bound, even at $e_0=3$. Consequently all four runs exist and every one has root at most 1000. Enumerate their prime prefixes, excluding overlapping labels and repeated ordinary successors. The full unrounded limits are checked by the [certificate](verify_seven_five_power.py).

For a fixed exponent put $V_0=V$, otherwise put $V_0=1$. Discard $CV_0\ge2$. Let $a_0\ge11$ be the smallest integer with $T_{a_0}>CV_0$, where $T_a=2/(1+2^{-a})$. For each retained core the strict inequality $T_{a_0}>CV$ is checked exactly. The actual $a$ is at least $a_0$, so
$$x<\frac{T_{a_0}+CV}{T_{a_0}-CV}.$$
Enumerate the remaining run for each prime $x$ in this interval. For the full ordinary support $U$ the binary exponent must be $a=\sum_{p\in U}v_2(p+1)$, since $v_2(5^e+1)=1$. Reject candidates for which $2^a+1$ introduces a prime outside the support. Finally, $2/[(1+2^{-a})\prod_{p\in U}(1+1/p)]-1$ must be $5^{-e}$. The following counts concern runs containing a label above 20000.

| Exponent | Small cores | Largest final-root ceiling | Large-label configurations | Binary source fits | Exact solutions |
|---|---:|---:|---:|---:|---:|
| 3 | 5 | 1771 | 1 | 0 | 0 |
| 4 | 2 | 0 (all fail before enumeration) | 0 | 0 | 0 |
| 5 | 2 | 6756 | 6 | 0 | 0 |
| All $e\ge6$ together | 2 | 180927 | 15118 | 1 | 0 |
| Independent direct run for all $e\ge41$ | 2 | 26648 | 877 | 0 | 0 |

At $e\ge41$, the two possibilities, besides the isolated 3 and repeated 5, are $(7,13),(11),(19,37),(31)$ and $(7,13),(11),(19,37,73),(79,157)$.

## The square $5^2$

The initial odd abundancy at 3 and 5 is $(4/3)(26/25)$, and 26 already supplies 13. Build the remaining singleton runs in increasing order of their roots. If the current product is $P<2$, choose the least $a\ge11$ with $T_a>P$. If $s$ runs remain, the next root $b$ must satisfy $P((b+1)/(b-1))^s>T_a$. Integer bisection gives a finite bound. Every ordinary divisor of $b+1$ is smaller than $b$, so belongs to the already selected runs; a later run rooted above $b$ has all its labels above $b$. The ordinary part must be squarefree and each of its factors must be unspent. It follows that $b=2^h5^wJ-1$ where $h\ge1$, $0\le w\le2$, and $J$ is the product of a subset of the available previous labels. All possibilities are included, including a legal empty subset. Complete each run by all its possible prime prefixes, track ordinary occurrences, and apply the same dyadic equality at completion. For zero through five remaining roots the counts of visited subcritical states are 137, 126, 75, 31, 8, 1. None satisfies the abundance identity. Independent replay of both parts was performed before publication.

This argument uses exact arithmetic on a finite collection of run patterns. The fifth power's exponent is recovered from the full balance and is never limited by an experimental upper cutoff.
