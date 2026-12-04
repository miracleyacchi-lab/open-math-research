# Exact scalar budgets and true source size caps with two arbitrarily long paths

Fix any real $\gamma>0$, any modulus $A\ge1$ and any finite set $S$ of primes to be avoided by new labels. There are arbitrarily large exponent pairs with
$$
 a\equiv134\pmod A,\quad e\equiv43\pmod A,\quad e/a\to\gamma
$$
and forests of **integer labels** obeying all the following conditions simultaneously.

* Each label $v$ is an odd integer $>1$ prime to 5, the labels are pairwise coprime, every non-root label occurs as a child exactly once, and $v+1$ is exactly the product of its children times $2^{h_v}5^{w_v}$. All new labels are $1\bmod3$ and avoid every prime in $S$. The number of terminal paths and branching vertices is bounded absolutely. Outside a fixed prime skeleton the forest consists of two unbranched paths, each of unbounded length.
* The true primary base valuations and the formal rows give $B_2=a+1$, $B_5=e$. The product of **all** binary-root labels is less than $(2^a+1)/5$, and that of all five-root labels less than $(5^e+1)/2$. Here $v_5(2^a+1)=1$ and $v_2(5^e+1)=1$. In particular every path top is below the corresponding genuine source bound, and the allocations obey the corrected subtractive size recurrence at every internal vertex.
* All growing-path nodes carry exactly the same positive five-charge $w$ within each example. Their number tends to infinity, and the largest individual five-charge divided by $e$ tends to zero. The example does not concentrate the five supply in one exceptional row.

Thus the combination of bounded width, exact scalar budgets and even the two separately normalized *product* size caps cannot force a threshold, including when $e$ is of the same order as $a$. This is a countermodel to that scalar deduction. The paths do **not** assert that the new labels are primes, that the root products divide or equal the genuine primary sources, or that the required abundance is exactly two. Composite but pairwise coprime labels cannot be replaced by prime rows without changing their successor factors. The prime skeleton itself already contains a root that cannot divide either true source. The baseline abundance is strictly greater than two; the root size inequalities by themselves lose this distinction.

## Construction

Start from the [29-prime skeleton](../supply-and-anchors-20261204/COLLISIONS.md), whose product of the factors $(1+1/p)$ exceeds 2. Adjoin the isolated prime terminals $49999=2^4 5^5-1$, $1249999=2^4 5^7-1$ and $7812499=2^2 5^9-1$. The combined ordinary charge totals are $H_0=81, W_0=42$. Put the isolated 3 on the five side and all the other skeleton components on the binary side. The baseline abundance factors $F_{2,0}$ and $F_{5,0}=4/3$ satisfy $F_{2,0}F_{5,0}>2$. Enlarge $A$ to a multiple of 60 and include 3 and all old labels in the avoidance set.

Choose large integers $n,d$ with $n+d+81\equiv134\pmod A$ and $d/n\to\gamma\log_2 5$. There are $n$ binary-path rows and $d$ five-path rows. For a parameter $T$ put
$$
 f_0=T-1,\quad g_0=K T-1,\qquad
 f_{i+1}=T f_i-1,\quad g_{j+1}=Tg_j-1,
$$
where $K=2^b$, $b>0$. Evaluate the first $n$ and $d$ polynomials respectively at the same $T=2^h5^w$; roots are the last labels in each list. All rows have $(h_v,w_v)=(h,w)$ except the five-side terminal, where the two-charge is $h+b$.

**Making the integer labels pairwise coprime.** We may choose $b\equiv0\pmod A$ arbitrarily large in a fixed progression so that $K\equiv1$ at all odd primes being avoided and at all odd prime divisors of $\prod_{k=1}^{d}(2^k-1)$. The polynomials $f_i$ are pairwise coprime over the rationals. In fact a common zero $z$ of $f_i$ and $f_{i+j}$ makes $1+z+\cdots+z^{j-1}=0$, so $z$ is a nontrivial root of unity. The equation $(z-1)f_i(z)=(z-2)z^{i+1}+1=0$ would yield $|z-2|=1$, impossible for $|z|=1,z\ne1$. For the $g$'s a common zero must also be a nontrivial root of unity of order at most $d$. Each such zero excludes at most one value of $K$, since $g_j(z)=f_j(z)+(K-1)z^{j+1}$. Likewise each zero of an $f_i$ excludes at most one $K$ per $g_j$; these zeros are nonzero. Avoid this finite list of exceptional values. Every pair of the resulting polynomials has nonzero integer resultant.

At $T=2$ we have $f_i(2)=1$ and $g_j(2)=1+(K-1)2^{j+1}$. The latter are pairwise coprime: a common prime for positions $i<j$ divides $2^{j-i}-1$, where $K\equiv1$. These evaluations avoid the specified odd primes. Take $L$ divisible by $A$ and by $r-1$ for every odd $r\ne5$ being avoided or dividing any pairwise resultant. If $h\equiv1$, $w\equiv0\pmod L$ and $h,w>0$, then $T\equiv2$ at every such $r$. A common prime divisor of two evaluated polynomials must divide their resultant, which is impossible by the test at 2. At 2 and 5 all labels are $-1$. Thus all new labels are mutually coprime and coprime to each old label. For large $T$ they also exceed every old label. This argument does not require factoring the resultants to know that a suitable finite $L$ exists.

**Meeting both product caps.** The actual exponents used for the model are
$$
 a=81+b+(n+d)h,\qquad e=43+(n+d)w .
$$
The congruence conditions give the stipulated primary valuations, including $v_3(5^e+1)=1$. The cancellation identity for the ordinary rows of either component reads $D_i=2^{H_i}5^{W_i}/F_i$, with $D_i$ the root product, $F_i=\prod_{v\in U_i}(1+1/v)$. The five component has $H_5=2+b+d h$; the binary component has $W_2=42+n w$. Choose
$$
 \log(2/F_{5,0})<Z=(43+nw)\log5-(2+b+dh)\log2<\log F_{2,0}.\tag{1}
$$
Since each $F_i\ge F_{i,0}$, this gives the stronger caps $5D_2<2^a$ and $2D_5<5^e$. All different components are disjoint, so both budgets are exact as stated.

For fixed $n,d,b,L$ the interval in (1) has positive width. Writing $h=1+Lt$ and $w=Ls$, the fractional parts of $s n\log5/(d\log2)$ are dense modulo one, since 2 and 5 are multiplicatively independent. Consequently (1) has solutions with $s,t$ arbitrarily large and positive. Take them so large relative to all previously chosen constants that $e/a$ differs from $(d/n)\log_5 2$ by $o(1)$ as $n,d\to\infty$. In particular changing the ratio of path lengths realizes every desired $\gamma$. The same construction allows $\gamma=0$ or an infinite limit by a diagonal choice if only those limits are desired.

The numerical check below replays the prime skeleton, exact row/size equations for concrete long paths, pairwise-coprimality certificates via resultants on small path lengths, and all five genuine controls. For very large exponents the cutoff example is verified by integer logarithm enclosures, avoiding construction of the gigantic formal labels. [Code](verify_scalar_forests.py) · [results](SCALAR_FOREST_LOG.txt).

[ScalarRootCaps.lean](ScalarRootCaps.lean) verifies the integer cross-multiplications from the two source normalizations and the two sides of (1) to the strict bounds on both root products. The irrational rotation, resultants and all-size construction are paper arguments. [Lean 4.33.1 kernel output](SCALAR_ROOT_KERNEL.txt).
