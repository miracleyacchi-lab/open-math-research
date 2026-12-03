# Five divides every unitary perfect number with at most seven anchors except 6

Suppose $5\nmid N$ and $N$ is unitary perfect. Then $N=6$ or its odd support has at least eight anchors. This strengthens the missing-5 bound obtained from individual run weights. The [seven-anchor bounded search](NETWORKS.md) and [missing-3 lower bound](MISSING_PRIMES.md) are used below.

Consider a hypothetical new solution with at most seven anchors. Its binary exponent satisfies $a\ge11$ by the published small-exponent classification. Its largest label exceeds 20000 since all known numbers appear in the bounded search, and the four known numbers other than 6 are divisible by 5. Delete a run whose labels exceed 20000. Its root $x$ is at least 1531 by the computation in [FOUR_NETWORKS.md](FOUR_NETWORKS.md). The other runs have product $G$ with
$$ G>U=(4096/2049)(1530/1532)>1.996. $$
The prime 3 must be present by the 75-anchor lower bound. It lies among the retained runs and has no regular child, since that child would be 5.

For small roots $b\ne3$ in the retained set, let $W_b$ be the largest possible run abundance subject to $5\nmid b^t+1$ and the anchor condition. For $b>1000$ we use $\lambda=1001/999$. The four largest $W_b$ for $7\le b\le1000$ all exceed $\lambda$, and their product times $(4/3)\lambda$ is less than $U$. Checking all these primes by trial division is part of the [certificate](verify_no_five.py). Thus there are exactly six retained runs, and every retained root is at most 1000: with at most four non-3 runs the product is still smaller, and any fifth non-3 run rooted above 1000 can contribute at most $\lambda$. The same bound applies if several roots are above the threshold.

If 3 has exponent greater than one it has exponent at least three, since $3^2+1$ is divisible by 5. Its run contributes at most $28/27$. Among the five other roots 7 gives at most $16/13$, 19 gives at most $10/9$ and all roots other than 7 and 19 give at most $12/11$. At $11,13,17$ this follows by inspecting their short paths, and above 19 it follows from the root envelope. Their combined product is less than $U$. We conclude that the 3-block is a singleton. Consequently at most one further root $b$ can have $3\mid b^t+1$.

For every prime $7\le b\le1000$, the certificate lists each prime run prefix, each choice of $t=1$ or $t>1$, and each choice of $3\mid b^t+1$ or its negation. It selects the least $t$ in each possible class also satisfying the anchor condition and $5\nmid b^t+1$. These tests are periodic modulo 4 apart from the isolated value $t=1$, so testing $1\le t\le5$ suffices. Substitution of the least exponent gives an upper bound for all exponents in its class. Selecting five distinct roots with at most one occurrence of $3\mid b^t+1$ and a total product with $4/3$ at least $U$ leaves exactly one possibility, even when overlapping paths are allowed in the upper bound:
$$ (3),\ (7,13),\ (11),\ (19^e,37,73),\ (31,61),\ (43). $$
All displayed exponents other than $e$ equal one. The exponent $e\ge2$ is even because $19\equiv-1\pmod5$.

The block $11+1$ supplies the entire single factor 3. Thus $a$ is even, and $5\nmid2^a+1$ forces $4\mid a$. In the order of the primes $3,7,11,13,19,31,37,43,61,73$ the multiplicative orders of 2 are respectively
$$ 2,3,10,12,18,5,36,14,60,9. $$
Their dyadic valuations are all at most two. For a prime divisor of $2^a+1$, its order has dyadic valuation $v_2(a)+1\ge3$. Therefore all prime divisors of $2^a+1$ belong to the deleted $x$-run.

Of the retained blocks only $37+1$ supplies 19, to the first power. (The block $19^e+1$ is 1 modulo 19.) Since $e\ge2$, and the binary block also supplies no 19, the missing run must supply another copy of 19. Its regular extensions supply only 2 and their own predecessors. All labels there are at least 1531, so $19\mid x^v+1$ for the exponent $v$ of its root. Because $19\equiv3\pmod4$, $-1$ is a quadratic nonresidue and $v$ must be odd. The block $x^v+1$ avoids 3 because 11 has used the full target there. Hence $x\equiv1\pmod3$. Every label $1+2^j(x-1)$ of this final run is 1 modulo 3. This contradicts $2^a+1\equiv2\pmod3$ because every one of its prime divisors was shown to belong to that run. This proves the assertion.

```sh
python verify_no_five.py
```

## The prime 7 is also compulsory

Every unitary perfect number with at most seven anchors other than $6,60,90,87360$ is divisible by $105$. The preceding result and the [missing-3 bound](MISSING_PRIMES.md) force 3 and 5. Assume 7 were absent. Delete a large run as above, retaining at most six runs with product $G>U$. The roots 3 and possibly 5 occur among these runs.

For roots other than 3,5,7 the five largest upper bounds obtained by starting from the smallest allowed exponent and continuing the run until its first composite are, in order,
$$ 80/73,\ 12/11,\ 18/17,\ 64/61,\ 24/23, $$
at $19,11,17,31,23$. If each remaining source must avoid 3, the corresponding list is
$$ 80/73,\ 64/61,\ 44/43,\ 320/313,\ 196/193, $$
at $19,31,43,79,97$. These lists only require checking primes up to 151: above that point the envelope $(b+1)/(b-1)$ is below both fifth-place bounds. At a root that must avoid 3, use exponent at least two when $b\equiv2\pmod3$.

If 3 and 5 have separate runs, their product is at most $(4/3)(26/25)$ and the first four entries of the first list bound the other runs. This gives $G<1.842$. If 3 has exponent at least two and its run contains 5, this run contributes at most $4/3$. The five entries of the first list give $G<1.848$. In the remaining case the run is precisely $3,5$, both singleton. Then the other roots must avoid 3 since $5+1=6$ exhausts it; multiplying the second list by $8/5$ gives $G<1.955$. All three bounds contradict the threshold.
